// dc_sharp.cpp - SHARP PICTURES (Dreamcast Options): the room backgrounds and their cut-out
// pages at twice the game's size, from the disc's HD/ folder.
//
// tools/hdart/make_hd_art.py makes them, once, on the PC: the Seamless HD Project's pictures
// (Real-ESRGAN upscales of the game's own for the cameras the pack has none of), with every
// cut-out page cut from its camera's sharp picture so the two stay in register. Each is a .pvq
// file beside the tree it stands in for - HD/USA/Stage1/RC1060.pvq for USA/Stage1/rc1060.pak,
// HD/USA/Objspr/OSP00060.pvq for its page, HD/DC/Stage8/ROOM8000_M3.pvq for a page kept inside
// a Director's Cut room file - holding a texture in the PowerVR's own compressed form (VQ: a
// 256-entry codebook of 2x2 blocks and a byte a block, tools/hdart/pvq.py). A 640x480 room
// picture is 130 KB of video memory that way, where the game's own 320x240 one is 170-256 KB,
// and the chip expands it as it draws.
//
// The room code keeps its own steps: a camera's .pvq is read into the room's picture cache in
// place of its .pak (load_room_bg, load_room_bg_masks), and when the camera is shown the game's
// own upload goes ahead with a stand-in picture while MarniDX_PVR.cpp takes the sharp texture
// for it (dc_sharp_next). A picture that could not be read or had no memory to go to is not given up:
// it is asked for again while the drive may still come back, whenever its camera comes up, and a few
// times while the camera stays (issue #2: rooms in their ordinary pictures after a pick-up). The stand-in - every 2x2 block of the sharp picture averaged, so the
// game's own size - is what ATMOSPHERE and the save picture read. A camera without a .pvq, or
// with SHARP PICTURES off, takes the .pak as before.
#include <kos.h>
#if __has_include(<zlib/zlib.h>)
#include <zlib/zlib.h>
#else
#include <zlib.h>          // newer kos-ports: kos/sysroot/dreamcast/include
#endif

#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "dc_settings.h"
#include "dc_sharp.h"
#include "../platform.h"
#include "../../Globals.h"
#include "../../system/AssetPath.h"
#include "../../system/HdTextures.h"

DcSharpTexture dc_sharp_next;

int dc_drive_again(uint64_t* since);    // platform.cpp: wait for a drive that lost its place
void dc_drive_ok(void);

namespace {

struct PvqHeader {
    char magic[4];
    uint16_t w, h, texW, texH, fmt, scale;
    uint32_t dataSize, packedSize;
};

enum { MAX_CAMS = 16 };
// spill: the key, read at the cut; unread: times in this room that the drive did not give it
struct Cached { const uint8_t* file; int size; char spill[48]; int unread; };
enum { GIVE_UP = 5 };       // ...after which the room does without: a bad spot on the disc stays bad
char s_pageKey[16][48];     // the pages noted while the room's objspr paks load, read after them
Cached s_bg[MAX_CAMS], s_page[MAX_CAMS];
int s_roomSharp = 0;        // this room was loaded with SHARP PICTURES on
int s_cacheEnd = 0;         // g_bgCacheBuffer bytes the backgrounds hold
char s_rdtKey[64];          // "DC/Stage8/ROOM8000": the room file, for the pages kept inside it
int s_have = -1;            // the disc carries HD/ (-1 not looked yet)
int s_reloadWanted = 0;     // SHARP PICTURES was switched: this room's pictures again (GameLoop.cpp)
int s_roomPicture = 0;      // the picture up is this room's camera (not a file, a map, the title)
uint8_t* s_texData = NULL;  // the texture being handed over
char s_pak[MAX_CAMS][64];   // the cameras' own pictures, by path (dc_sharp_pak_late)
bool s_pakLate[MAX_CAMS];   // that one is not in the cache
int s_shownCam = -1;        // the camera whose picture was asked for last
int s_missedBg = -1, s_missedPage = -1;     // a camera that went up without its sharp picture, its page
int s_missedTries = 0;      // times it was shown again for that
uint64_t s_missedAt = 0;

// The file's name on the disc: "<root>HD/<TREE>/<path>.pvq" for a game path ("stage1\rc1060.pak").
bool SharpPath(const char* key, char* out, size_t size)
{
    char rel[160], path[300];
    snprintf(rel, sizeof(rel), "%s.pvq", key);
    if (AssetSiblingPath("HD", rel, path, sizeof(path)) == NULL) return false;
    plat_normalize_path(path, out, size);
    return true;
}

// Read a .pvq into dst (at most room bytes; dst NULL: into *made, a buffer of its own that the caller
// frees). Returns its size, 0 when the disc has none, minus its size when it does not fit, kUnread when
// it is there and did not come. (The disc's own calls: a stdio fseek to the end reads the file's last
// sector.) A read that fails is asked for again for as long as the drive may still come back: asked
// once, the drive was on its feet again by the time the .pak was wanted, and the room took that.
// (wait false: asked once, for a cut in play, where nothing hides the wait. kNoHeap: no buffer for it.)
const int kUnread = INT_MIN, kNoHeap = INT_MIN + 1;
int ReadPvq(const char* key, uint8_t* dst, int room, uint8_t** made = NULL, bool wait = true)
{
    char path[300];
    if (!SharpPath(key, path, sizeof(path))) return 0;
    uint64_t since = 0;
    do {
        errno = 0;
        file_t f = fs_open(path, O_RDONLY);
        if (f == FILEHND_INVALID) {
            if (errno == ENOENT) return 0;
            continue;
        }
        const int size = (int)fs_total(f);
        if (dst != NULL && size > room) { fs_close(f); return -size; }
        if (size <= (int)sizeof(PvqHeader)) { fs_close(f); return 0; }
        // on a 32-byte line the drive reads the file in one go (kos_fs_iso9660.c), not 64 KB at a time
        uint8_t* to = dst != NULL ? dst : (uint8_t*)memalign(32, size);
        if (to == NULL) { fs_close(f); return kNoHeap; }
        const int got = (int)fs_read(f, to, (size_t)size);
        fs_close(f);
        if (got == size) {
            dc_drive_ok();
            if (memcmp(to, "PVQ1", 4) == 0) { if (made != NULL) *made = to; return size; }
            if (dst == NULL) free(to);
            return 0;
        }
        if (dst == NULL) free(to);
    } while (wait && dc_drive_again(&since));
    printf("[sharp] %s could not be read\n", key);
    return kUnread;
}

// The shown camera's sharp picture or page did not go up: remembered for dc_sharp_show_again_due.
void Missed(int& which)
{
    which = s_shownCam;
    s_missedAt = timer_ms_gettime64();
}

// The texture of a cached .pvq, unpacked, armed for the next upload of a picture its size (MarniDX_PVR.cpp
// checks). When `ps1` is given the picture must be w x h, and the stand-in is written there: w x h
// PlayStation 16-bit pixels.
bool Arm(const uint8_t* file, int fileSize, int w, int h, uint16_t* ps1)
{
    dc_sharp_disarm();
    if (file == NULL) return false;
    PvqHeader hd;
    memcpy(&hd, file, sizeof(hd));
    // what was read is checked again: something may have used the cache since
    if (memcmp(hd.magic, "PVQ1", 4) != 0 || hd.texW < 8 || hd.texW > 1024 || hd.texH < 8 || hd.texH > 1024 ||
        hd.dataSize != 2048 + (uint32_t)(hd.texW / 2) * (hd.texH / 2) ||
        (hd.packedSize != 0 && hd.packedSize + sizeof(hd) > (uint32_t)fileSize)) return false;
    if (ps1 != NULL && (hd.w != w || hd.h != h)) return false;
    w = hd.w;
    h = hd.h;
    s_texData = (uint8_t*)memalign(32, hd.dataSize);
    if (s_texData == NULL) return false;
    uLongf n = hd.dataSize;
    const int ok = hd.packedSize == 0
        ? (memcpy(s_texData, file + sizeof(hd), hd.dataSize), Z_OK)
        : uncompress(s_texData, &n, file + sizeof(hd), (uLong)hd.packedSize);
    if (ok != Z_OK || n != hd.dataSize) { dc_sharp_disarm(); return false; }

    if (ps1 != NULL) {
        // each codeword's four texels averaged, as a PlayStation pixel (red in the low bits)
        uint16_t avg[256];
        const uint16_t* cb = (const uint16_t*)s_texData;
        for (int i = 0; i < 256; i++) {
            int r = 0, g = 0, b = 0;
            for (int t = 0; t < 4; t++) {
                const uint16_t c = cb[i * 4 + t];
                if (hd.fmt == 0) { r += c >> 11; g += (c >> 6) & 31; b += c & 31; }
                else { r += (c >> 10) & 31; g += (c >> 5) & 31; b += c & 31; }
            }
            avg[i] = (uint16_t)(((r + 2) >> 2) | (((g + 2) >> 2) << 5) | (((b + 2) >> 2) << 10));
        }
        // the blocks are twiddled: a run of min x min squares, y in the even bits and x in the odd
        const int bw = hd.texW / 2, bh = hd.texH / 2, m = bw < bh ? bw : bh;
        int lg = 0;
        while ((1 << lg) < m) ++lg;
        static uint32_t tw[512], col[512];
        for (int i = 0; i < m; i++) {
            uint32_t v = 0;
            for (int bit = 0; bit < 10; bit++) v |= ((uint32_t)(i >> bit) & 1u) << (2 * bit);
            tw[i] = v;
        }
        for (int x = 0; x < w && x < bw; x++) col[x] = (tw[x & (m - 1)] << 1) + (uint32_t)(x >> lg) * m * m;
        const uint8_t* idx = s_texData + 2048;
        for (int y = 0; y < h && y < bh; y++) {
            const uint8_t* row = idx + tw[y & (m - 1)] + (uint32_t)(y >> lg) * m * m;
            uint16_t* out = ps1 + y * w;
            for (int x = 0; x < w; x++) out[x] = avg[row[col[x]]];
        }
    }
    dc_sharp_next.data = s_texData;
    dc_sharp_next.size = (int)hd.dataSize;
    dc_sharp_next.w = w;
    dc_sharp_next.h = h;
    dc_sharp_next.texW = hd.texW;
    dc_sharp_next.texH = hd.texH;
    dc_sharp_next.alpha = hd.fmt == 1;
    dc_sharp_next.scale = hd.scale;
    return true;
}

}  // namespace

int dc_sharp_have(void)
{
    if (s_have < 0) {
        // the first room picture of the game, which every disc carries. Only an answer is kept: a
        // look that failed on the drive is no "no" for the rest of the session.
        char path[300];
        file_t f = FILEHND_INVALID;
        if (SharpPath("USA/Stage1/RC1000", path, sizeof(path))) {
            uint64_t since = 0;
            do {
                errno = 0;
                f = fs_open(path, O_RDONLY);
            } while (f == FILEHND_INVALID && errno != ENOENT && dc_drive_again(&since));
            if (f == FILEHND_INVALID && errno != ENOENT) return 0;
        }
        s_have = f != FILEHND_INVALID;
        if (f != FILEHND_INVALID) fs_close(f);
        printf("[sharp] HD pictures on this disc: %s\n", s_have ? "yes" : "no");
    }
    return s_have;
}

void dc_sharp_disarm(void)
{
    if (s_texData != NULL) free(s_texData);
    s_texData = NULL;
    memset(&dc_sharp_next, 0, sizeof(dc_sharp_next));
}

// ---- the hooks the room code calls (RoomBackgroundWebp.h names; pc_only.cpp has the rest) ---

void room_bg_webp_reset(void)
{
    memset(s_bg, 0, sizeof(s_bg));
    memset(s_page, 0, sizeof(s_page));
    memset(s_pageKey, 0, sizeof(s_pageKey));
    memset(s_pak, 0, sizeof(s_pak));
    memset(s_pakLate, 0, sizeof(s_pakLate));
    s_shownCam = s_missedBg = s_missedPage = -1;
    s_missedTries = 0;
    s_cacheEnd = 0;
    s_roomSharp = g_dcSet.sharp && dc_sharp_have();
    s_reloadWanted = 0;         // a room being loaded takes the setting as it is
}

void dc_sharp_setting_changed(void) { s_reloadWanted = 1; }
void dc_sharp_room_picture(void) { s_roomPicture = 1; }
void dc_sharp_other_picture(void) { s_roomPicture = 0; }

int dc_sharp_reload_due(void)
{
    if (!s_reloadWanted || !s_roomPicture) return 0;
    s_reloadWanted = 0;
    return 1;
}

void dc_sharp_missed(void) { Missed(dc_sharp_next.alpha ? s_missedPage : s_missedBg); }

// (few and further and further apart: each is a cut's work, and a reading one may wait for the drive)
int dc_sharp_show_again_due(void)
{
    if (!s_roomPicture || s_shownCam < 0 || (s_missedBg != s_shownCam && s_missedPage != s_shownCam) ||
        s_missedTries >= 6 || timer_ms_gettime64() - s_missedAt < (1000u << s_missedTries)) return 0;
    s_missedAt = timer_ms_gettime64();
    s_missedTries++;
    printf("[sharp] camera %d again, for its sharp picture\n", s_shownCam);
    return 1;
}

// How much of the cache the game's own picture would take, against what is left of it. (A room's .paks
// all fit; a .pak loaded for a sharp file that did not could run past the end.)
int dc_sharp_pak_fits(const char* gamePath, int room)
{
    if (!s_roomSharp) return 1;
    char path[300];
    plat_normalize_path(gamePath, path, sizeof(path));
    errno = 0;
    file_t f = fs_open(path, O_RDONLY);
    // no such file: LoadFile answers for it. One the drive did not give: it may by the time LoadFile
    // asks, at a size nobody checked - so not into the cache, it is read at the cut
    if (f == FILEHND_INVALID) return errno == ENOENT;
    const int size = (int)fs_total(f);
    fs_close(f);
    return size >= 0 && size <= room;
}

void dc_sharp_note_pak(const char* gamePath, int cam, int cached)
{
    if (cam < 0 || cam >= MAX_CAMS) return;
    snprintf(s_pak[cam], sizeof(s_pak[cam]), "%s", gamePath);
    s_pakLate[cam] = !cached;
}

const char* dc_sharp_pak_late(int cam)
{
    return cam >= 0 && cam < MAX_CAMS && s_pakLate[cam] ? s_pak[cam] : NULL;
}

void room_hd_note_room(const char* rdtPath)
{
    if (AssetSourceKey(rdtPath, s_rdtKey, sizeof(s_rdtKey)) == NULL) s_rdtKey[0] = '\0';
}

int dc_sharp_cache_bg(const char* gamePath, int cam, void* dst, int room)
{
    if (!s_roomSharp || cam < 0 || cam >= MAX_CAMS) return 0;
    char key[128];
    if (AssetSourceKey(gamePath, key, sizeof(key)) == NULL) return 0;
    const int size = ReadPvq(key, (uint8_t*)dst, room);
    if (size < 0) snprintf(s_bg[cam].spill, sizeof(s_bg[cam].spill), "%s", key);
    if (size == kUnread) s_bg[cam].unread = 1;
    if (size <= 0) return 0;
    s_bg[cam].file = (const uint8_t*)dst;
    s_bg[cam].size = size;
    return (size + 31) & ~31;
}

void dc_sharp_bg_end(int cacheBytes)
{
    s_cacheEnd = (cacheBytes + 31) & ~31;
}

// A cut-out page: from the objspr file (`gamePath`) or, for a page inside the room file, by camera
// (gamePath NULL). Kept in the picture cache behind the backgrounds when there is room; a page
// that does not fit is read from the disc when its camera comes up.
void dc_sharp_note_page(const char* gamePath, int cam)
{
    if (!s_roomSharp || cam < 0 || cam >= MAX_CAMS) return;
    memset(&s_page[cam], 0, sizeof(s_page[cam]));
    s_pageKey[cam][0] = 0;
    char key[128];
    // (a Battle Game arena's page is its own room file's, SATURN/Stage8/ROOM80x0_M<cam>: the page
    // inside a room file is laid out differently from the campaign room's objspr page)
    if (gamePath != NULL) {
        if (AssetSourceKey(gamePath, key, sizeof(key)) == NULL) return;
    } else {
        if (s_rdtKey[0] == '\0') return;
        snprintf(key, sizeof(key), "%s_M%d", s_rdtKey, cam);
    }
    snprintf(s_pageKey[cam], sizeof(s_pageKey[cam]), "%s", key);
}

// After the room's objspr paks: the noted pages, in camera order - one stretch of the disc
// (dc/hd_sort.py puts a room's .pvq files together behind its own files), where reading each
// beside its pak went back and forth between the two for every camera.
void dc_sharp_cache_pages(void)
{
    if (!s_roomSharp) return;
    for (int cam = 0; cam < MAX_CAMS; cam++) {
        const char* key = s_pageKey[cam];
        if (key[0] == '\0') continue;
        uint8_t* at = g_bgCacheBuffer + s_cacheEnd;
        const int size = ReadPvq(key, at, (int)sizeof(g_bgCacheBuffer) - s_cacheEnd);
        if (size < 0) snprintf(s_page[cam].spill, sizeof(s_page[cam].spill), "%s", key);
        if (size == kUnread) s_page[cam].unread = 1;
        if (size <= 0) continue;
        s_page[cam].file = at;
        s_page[cam].size = size;
        s_cacheEnd += (size + 31) & ~31;
    }
}

// A file read into a buffer of its own for the upload. Returns ReadPvq's answer; `ok`: it is armed.
int ArmFile(const char* key, int w, int h, uint16_t* ps1, bool wait, bool& ok)
{
    uint8_t* buf = NULL;
    const int size = ReadPvq(key, NULL, 0, &buf, wait);
    ok = size > 0 && Arm(buf, size, w, h, ps1);
    free(buf);
    return size;
}

// A camera's file that did not fit the cache, or could not be read when the room was loaded. The drive is waited for once per room and picture, no more:
// behind a bad spot on the disc every cut to the camera would have stood still for it.
bool ArmSpilled(Cached& c, int w, int h, uint16_t* ps1)
{
    bool ok;
    const int size = ArmFile(c.spill, w, h, ps1, c.unread == 0, ok);
    if (size == kUnread) c.unread++;
    else if (size > 0) c.unread = 0;
    return ok;
}

// A camera's kept file, or the disc's when it is not kept. `missed`: marked when there is one and it
// could not be had.
static int ArmKept(Cached& c, int w, int h, uint16_t* ps1, int& missed)
{
    if (c.file == NULL && c.spill[0] == '\0') return 0;     // the disc has none for this camera
    if (c.file == NULL && c.unread >= GIVE_UP) { missed = -1; return 0; }
    const bool ok = c.file != NULL ? Arm(c.file, c.size, w, h, ps1) : ArmSpilled(c, w, h, ps1);
    if (ok) { missed = -1; dc_sharp_next.room = 1; }
    else Missed(missed);
    return ok ? 1 : 0;
}

// (a cut puts the page up first, then the picture)
static void Showing(int cam)
{
    if (cam != s_shownCam) { s_shownCam = cam; s_missedTries = 0; s_missedBg = s_missedPage = -1; }
}

// The game's own picture was read at the cut: not to be had, it is asked for again like a sharp one.
void dc_sharp_pak_read(int cam, int ok)
{
    if (cam < 0 || cam >= MAX_CAMS) return;
    Showing(cam);
    if (!ok) Missed(s_missedBg);
    else if (!s_roomSharp || (s_bg[cam].file == NULL && s_bg[cam].spill[0] == '\0')) s_missedBg = -1;
}

int dc_sharp_bg(int cam, uint16_t* ps1, int w, int h)
{
    if (!s_roomSharp || cam < 0 || cam >= MAX_CAMS) return 0;
    Showing(cam);
    const int ok = ArmKept(s_bg[cam], w, h, ps1, s_missedBg);
    // the cache holds the sharp file where the game's own would be: that one comes from the disc
    if (!ok && s_bg[cam].file != NULL) s_pakLate[cam] = true;
    return ok;
}

int dc_sharp_page(int cam)
{
    if (!s_roomSharp || cam < 0 || cam >= MAX_CAMS) return 0;
    Showing(cam);
    return ArmKept(s_page[cam], 0, 0, NULL, s_missedPage);
}

// ---- model skins: the bank a TIM went into, named after its file (TmdAnimation.cpp) -----------
// MarniSystem.cpp's HdModelKeyFor reads these back when the bank's palettes become textures, and
// dc_sharp_model arms the skin "<key>_M<palette>" (HD/USA/Enemy/EM1010_M0.pvq).

namespace {
struct Owner { const void* owner; const void* tag; char key[48]; bool perPalette; };
Owner s_owners[256];
int s_ownerNext = 0;        // when every entry is taken, the next one is replaced (the oldest)
}

void HdTextures_SetOwnerKey(const void* owner, const void* tag, const char* key)
{
    if (owner == NULL) return;
    Owner* free_ = NULL;
    for (Owner& o : s_owners) {
        if (o.owner == owner) { o.owner = NULL; }
        if (o.owner == NULL && free_ == NULL) free_ = &o;
    }
    if (key == NULL || key[0] == '\0') return;
    if (free_ == NULL) {
        free_ = &s_owners[s_ownerNext];
        s_ownerNext = (s_ownerNext + 1) % (int)(sizeof(s_owners) / sizeof(s_owners[0]));
    }
    free_->owner = owner;
    free_->tag = tag;
    free_->perPalette = false;
    snprintf(free_->key, sizeof(free_->key), "%s", key);
}

void HdTextures_SetOwnerKeyPerPalette(const void* owner, const void* tag, const char* key)
{
    HdTextures_SetOwnerKey(owner, tag, key);
    for (Owner& o : s_owners) if (o.owner == owner) o.perPalette = true;
}

bool HdTextures_OwnerPerPalette(const void* owner)
{
    for (const Owner& o : s_owners) if (o.owner == owner) return o.perPalette;
    return false;
}

const char* HdTextures_OwnerKey(const void* owner, const void** tag)
{
    for (const Owner& o : s_owners) {
        if (o.owner == owner) {
            if (tag != NULL) *tag = o.tag;
            return o.key;
        }
    }
    return NULL;
}

int dc_sharp_model(const char* key, int palette, int w, int h)
{
    dc_sharp_disarm();
    if (!g_dcSet.sharp || key == NULL || !dc_sharp_have()) return 0;
    char name[96];
    snprintf(name, sizeof(name), "%s_M%d", key, palette);
    bool ok;
    ArmFile(name, w, h, NULL, true, ok);
    if (!ok) return 0;
    dc_sharp_next.smooth = 1;
    return 1;
}

// A file's name for its skin (the doors, DoorSystem.cpp): "USA/Item_m1/DOOR00", empty with
// SHARP PICTURES off.
const char* HdTextures_KeyForPath(const char* path, char* out, size_t outSize)
{
    if (out == NULL || outSize == 0) return "";
    if (!g_dcSet.sharp || !dc_sharp_have() || path == NULL || AssetSourceKey(path, out, outSize) == NULL)
        out[0] = 0;
    return out;
}

// ---- textures made straight from a loaded file (the status screen, item pictures, files) -------
// LoadFile notes where each file went (HdTextures_NoteLoad); a texture whose pixels lie inside one
// is named after the file and where in it they start: HD/USA/Data/STATUS_O14.pvq for pixels at
// byte 0x14 of status.tim. MarniDX::CreateTexture asks (dc_sharp_from_file) when nothing is armed.

namespace {
struct Loaded { const uint8_t* at; size_t size; char key[56]; };
Loaded s_loaded[8];
int s_loadedNext = 0;
}

void HdTextures_NoteLoad(const void* buffer, size_t size, const char* assetPath)
{
    if (buffer == NULL || assetPath == NULL) return;
    Loaded& l = s_loaded[s_loadedNext];
    s_loadedNext = (s_loadedNext + 1) % (int)(sizeof(s_loaded) / sizeof(s_loaded[0]));
    // a later load into the same buffer replaces what was there
    for (Loaded& o : s_loaded) if (o.at == (const uint8_t*)buffer) o.at = NULL;
    l.at = (const uint8_t*)buffer;
    l.size = size;
    if (AssetSourceKey(assetPath, l.key, sizeof(l.key)) == NULL) l.at = NULL;
}

namespace {
const void* s_scope = NULL;     // the file bytes a loader is building textures from (HdBufferScope)
}

// A loader that converts a file's pixels before the upload (LoadTexturePage) names the file's bytes
// for the uploads it makes: those are then named by where in the file the scope starts.
HdBufferScope::HdBufferScope(const void* buffer) { s_scope = buffer; }
// (the scope ends in HdTextures_EndSource, which every naming scope calls)
void HdTextures_EndSource(void) { s_scope = NULL; }

int dc_sharp_from_file(const void* pixels, int w, int h)
{
    if (!g_dcSet.sharp || !dc_sharp_have()) return 0;
    const uint8_t* p = (const uint8_t*)(s_scope != NULL ? s_scope : pixels);
    if (p == NULL) return 0;
    for (const Loaded& l : s_loaded) {
        if (l.at == NULL || p < l.at || p >= l.at + l.size) continue;
        char name[80];
        snprintf(name, sizeof(name), "%s_O%X", l.key, (unsigned)(p - l.at));
#ifdef RE1_DC_TRACE
        printf("[sharp] %dx%d from %s\n", w, h, name);
#endif
        bool ok;
        ArmFile(name, w, h, NULL, true, ok);
        return ok ? 1 : 0;
    }
    return 0;
}

// The file a buffer was loaded from, by its name (the item views: "USA/item_m2/i05v", MainMenu.cpp);
// empty when it is not one LoadFile just filled, or with SHARP PICTURES off.
const char* HdTextures_KeyForBuffer(const void* buffer, char* out, size_t outSize)
{
    if (out == NULL || outSize == 0) return "";
    out[0] = 0;
    if (!g_dcSet.sharp || buffer == NULL) return out;
    for (const Loaded& l : s_loaded) {
        if (l.at == (const uint8_t*)buffer) { snprintf(out, outSize, "%s", l.key); break; }
    }
    return out;
}

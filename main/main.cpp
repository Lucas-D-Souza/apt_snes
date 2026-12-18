#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <string>
#include <sys/stat.h>
#include <vector>

#include "esp_attr.h"
#include "esp_heap_caps.h"
#include "esp_log.h"
#include "esp_timer.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "lvgl.h"

#include "apt_splash.hpp"
#include "emu_hal.hpp"

extern "C" {
#include "snes9x.h"
}

namespace {

constexpr const char *kTag            = "AptSNES";
constexpr const char *kRomDir         = "/sdcard/roms/snes";
constexpr const char *kSaveDir        = "/sdcard/saves/snes";
constexpr uint32_t    kAudioRate      = 22050;
constexpr int         kMaxAudioFrames = 480; // Cobre NTSC (368) e PAL (441)

// Geometria Retrato: 320x280 (1,25x exato sobre 256x224, coordenadas pares p/ CO5300)
constexpr int kDstW       = 320;
constexpr int kDstH       = 280;
constexpr int kSliceDstH  = 20;
constexpr int kSliceCount = kDstH / kSliceDstH; // 14 fatias
constexpr int kVideoX     = 44;
constexpr int kVideoY     = 44;

// Geometria Paisagem: 448x392 (1,75x exato sobre 256x224, 90° anti-horario)
constexpr int kLandW       = 448; // 256 * 7 / 4 (ao longo de py fisico)
constexpr int kLandH       = 392; // 224 * 7 / 4 (ao longo de px fisico)
constexpr int kLandPxStart = 8;   // 8..400 (par)
constexpr int kLandPyStart = 26;  // 26..474 (par)
constexpr int kLandSlicePy = 14;  // 2 grupos de 7 linhas fisicas (par)
constexpr int kLandSlices  = kLandW / kLandSlicePy; // 32 fatias

static constexpr uint8_t kMap7to4[7] = {0, 0, 1, 2, 2, 3, 3};

struct RomEntry {
    std::string filename;
    std::string display_name;
    std::string full_path;
};

// Tabela Y retrato + buffer de transposicao paisagem em DRAM (evita cache thrashing na PSRAM)
DRAM_ATTR uint16_t s_ymap[kDstH]               = {};
DRAM_ATTR uint16_t s_land_cols[8][SNES_HEIGHT] = {};

// Double-buffer de framebuffer em PSRAM (ping-pong Core 1 -> Core 0) + buffers DMA internos
uint16_t *s_snes_fb[2] = {nullptr, nullptr}; // 256 x 239 RGB565 LE (PSRAM)
uint8_t  *s_subscreen  = nullptr;            // 256 x 239 x 2 (PSRAM)
uint8_t  *s_zbuffer    = nullptr;            // 256 x 239 (PSRAM)
uint8_t  *s_subzbuffer = nullptr;            // 256 x 239 (PSRAM)
int16_t  *s_audio_buf  = nullptr;            // kMaxAudioFrames * 2 estereo (PSRAM)
uint16_t *s_dma_buf[2] = {nullptr, nullptr};
int       s_dma_idx    = 0;

// Estado do emulador
std::vector<RomEntry> s_roms;
std::string           s_cur_rom_base;
std::atomic<int>      s_volume_pct{75};
std::atomic<bool>     s_audio_on{true};
bool                  s_snes_inited = false;

std::atomic<bool>     s_running{false};
std::atomic<bool>     s_paused{false};
std::atomic<bool>     s_landscape{false};
std::atomic<bool>     s_emu_is_paused{false};
std::atomic<bool>     s_video_busy{false};
std::atomic<int>      s_blit_idx{-1};
std::atomic<bool>     s_clear_screen_req{false};
std::atomic<bool>     s_exit_game{false};
std::atomic<bool>     s_exit_factory{false};
std::atomic<bool>     s_menu_req{false};
std::atomic<bool>     s_resume_req{false};
std::atomic<bool>     s_reset_req{false};
std::atomic<int>      s_launch_idx{-1};
std::atomic<uint32_t> s_pad_state{0};

TaskHandle_t          s_emu_task   = nullptr;
TaskHandle_t          s_video_task = nullptr;
TaskHandle_t          s_input_task = nullptr;

// Objetos LVGL
lv_obj_t *s_scr_menu       = nullptr;
lv_obj_t *s_scr_play       = nullptr;
lv_obj_t *s_pause_ov       = nullptr;
lv_obj_t *s_lbl_menu_sub   = nullptr;
lv_obj_t *s_lbl_menu_ctrl  = nullptr;
lv_obj_t *s_lbl_menu_pair  = nullptr;
lv_obj_t *s_lbl_vol        = nullptr;
lv_obj_t *s_lbl_pause_ctrl = nullptr;
lv_obj_t *s_lbl_status     = nullptr;

// ============================================================
// UTILITARIOS DE ARQUIVOS E SRAM (.srm)
// ============================================================
void ensure_dir(const char *path)
{
    struct stat st = {};
    if (stat(path, &st) != 0) mkdir(path, 0777);
}

bool has_snes_ext(const std::string &name)
{
    size_t dot = name.find_last_of('.');
    if (dot == std::string::npos) return false;
    std::string ext = name.substr(dot);
    for (char &c : ext) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    return (ext == ".sfc" || ext == ".smc");
}

std::string strip_ext(const std::string &name)
{
    size_t pos = name.find_last_of('.');
    return (pos == std::string::npos) ? name : name.substr(0, pos);
}

std::string make_save_path(const char *ext)
{
    return std::string(kSaveDir) + "/" + s_cur_rom_base + ext;
}

size_t get_sram_bytes(void)
{
    if (!Memory.SRAM || Memory.SRAMSize == 0) return 0;
    size_t sz = static_cast<size_t>(1U << (Memory.SRAMSize + 3)) * 128U;
    if (sz > SRAM_SIZE) sz = SRAM_SIZE;
    return sz;
}

void load_sram_file(void)
{
    size_t sz = get_sram_bytes();
    if (sz == 0) return;
    std::string path = make_save_path(".srm");
    FILE *f = fopen(path.c_str(), "rb");
    if (!f) return;
    size_t rd = fread(Memory.SRAM, 1, sz, f);
    fclose(f);
    CPU.SRAMModified = false;
    ESP_LOGI(kTag, "SRAM carregada: %s (%u B)", path.c_str(), (unsigned)rd);
}

void save_sram_file(bool force)
{
    size_t sz = get_sram_bytes();
    if (sz == 0) return;
    if (!force && !CPU.SRAMModified) return;
    std::string path = make_save_path(".srm");
    FILE *f = fopen(path.c_str(), "wb");
    if (!f) return;
    fwrite(Memory.SRAM, 1, sz, f);
    fclose(f);
    CPU.SRAMModified = false;
    ESP_LOGI(kTag, "SRAM salva: %s (%u B)", path.c_str(), (unsigned)sz);
}

void scan_roms(void)
{
    s_roms.clear();
    if (!emu_hal::sd_is_mounted()) return;

    ensure_dir("/sdcard/roms");
    ensure_dir(kRomDir);
    ensure_dir("/sdcard/saves");
    ensure_dir(kSaveDir);

    DIR *dir = opendir(kRomDir);
    if (!dir) return;

    struct dirent *ent = nullptr;
    while ((ent = readdir(dir)) != nullptr) {
        if (ent->d_name[0] == '.') continue;
        std::string fname = ent->d_name;
        if (!has_snes_ext(fname)) continue;
        RomEntry r;
        r.filename     = fname;
        r.display_name = strip_ext(fname);
        r.full_path    = std::string(kRomDir) + "/" + fname;
        s_roms.push_back(std::move(r));
    }
    closedir(dir);

    std::sort(s_roms.begin(), s_roms.end(), [](const RomEntry &a, const RomEntry &b) {
        return a.display_name < b.display_name;
    });
    ESP_LOGI(kTag, "Encontradas %u ROMs em %s", (unsigned)s_roms.size(), kRomDir);
}

void update_menu_ctrl_labels(void)
{
    bool en   = emu_hal::ext_pad_is_enabled();
    bool conn = emu_hal::ext_pad_is_connected();
    bool pair = emu_hal::ext_pad_is_pairing();

    if (s_lbl_menu_sub) {
        const char *cst = pair ? "Pareando..." : (conn ? "Ctrl OK" : (en ? "Aguard. Ctrl" : "Touch"));
        lv_label_set_text_fmt(s_lbl_menu_sub, "%s  |  Bat: %u%%",
                              cst, (unsigned)emu_hal::get_battery_percent());
    }
    if (s_lbl_menu_ctrl) {
        lv_label_set_text(s_lbl_menu_ctrl, en ? "Ctrl Ext: ON" : "Ctrl Ext: OFF");
    }
    if (s_lbl_menu_pair) {
        lv_label_set_text(s_lbl_menu_pair, pair ? "Pareando..." : "Parear");
    }
}

void update_pause_ctrl_label(void)
{
    if (!s_lbl_pause_ctrl) return;
    const char *st = emu_hal::ext_pad_is_pairing() ? "Pareando..."
                   : (emu_hal::ext_pad_is_connected() ? "OK"
                   : (emu_hal::ext_pad_is_enabled() ? "ON" : "OFF"));
    lv_label_set_text_fmt(s_lbl_pause_ctrl, "Ctrl Ext: %s (Toque p/ Parear)", st);
}

// ============================================================
// PIPELINE DE VIDEO ASSINCRONO NO CORE 0: RETRATO E PAISAGEM
// ============================================================
void init_portrait_ymap(void)
{
    for (int dy = 0; dy < kDstH; dy++) {
        s_ymap[dy] = static_cast<uint16_t>((dy * SNES_HEIGHT) / kDstH);
    }
}

inline void IRAM_ATTR expand_line_256_to_320_bswap(const uint16_t *src, uint16_t *dst)
{
    for (int i = 0; i < 256; i += 4) {
        uint16_t p0 = __builtin_bswap16(src[i + 0]);
        uint16_t p1 = __builtin_bswap16(src[i + 1]);
        uint16_t p2 = __builtin_bswap16(src[i + 2]);
        uint16_t p3 = __builtin_bswap16(src[i + 3]);
        dst[0] = p0;
        dst[1] = p1;
        dst[2] = p1;
        dst[3] = p2;
        dst[4] = p3;
        dst += 5;
    }
}

void snes_blit_portrait(const uint16_t *fb)
{
    for (int slice = 0; slice < kSliceCount; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int dy_base = slice * kSliceDstH;
        int prev_sy = -1;
        uint16_t *dst_row = out;

        for (int r = 0; r < kSliceDstH; r++) {
            int sy = s_ymap[dy_base + r];
            if (sy == prev_sy && r > 0) {
                memcpy(dst_row, dst_row - kDstW, kDstW * sizeof(uint16_t));
            } else {
                const uint16_t *src_row = fb + sy * SNES_WIDTH;
                expand_line_256_to_320_bswap(src_row, dst_row);
                prev_sy = sy;
            }
            dst_row += kDstW;
        }

        int y0 = kVideoY + dy_base;
        emu_hal::display_draw_bitmap(kVideoX, y0, kVideoX + kDstW, y0 + kSliceDstH, out);
    }
}

void IRAM_ATTR snes_blit_landscape(const uint16_t *fb)
{
    for (int slice = 0; slice < kLandSlices; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int py_off  = slice * kLandSlicePy;
        int sx_base = (kLandSlices - 1 - slice) * 8;

        // Transpoe 8 colunas contiguas da PSRAM para DRAM ja em big-endian RGB565
        const uint16_t *row_ptr = fb + sx_base;
        for (int y = 0; y < SNES_HEIGHT; y++) {
            s_land_cols[0][y] = __builtin_bswap16(row_ptr[0]);
            s_land_cols[1][y] = __builtin_bswap16(row_ptr[1]);
            s_land_cols[2][y] = __builtin_bswap16(row_ptr[2]);
            s_land_cols[3][y] = __builtin_bswap16(row_ptr[3]);
            s_land_cols[4][y] = __builtin_bswap16(row_ptr[4]);
            s_land_cols[5][y] = __builtin_bswap16(row_ptr[5]);
            s_land_cols[6][y] = __builtin_bswap16(row_ptr[6]);
            s_land_cols[7][y] = __builtin_bswap16(row_ptr[7]);
            row_ptr += SNES_WIDTH;
        }

        int prev_sx = -1;
        uint16_t *dst_row = out;

        for (int r = 0; r < kLandSlicePy; r++) {
            int lx = (kLandW - 1) - (py_off + r);
            int sx = (lx / 7) * 4 + kMap7to4[lx % 7];

            if (sx == prev_sx && r > 0) {
                memcpy(dst_row, dst_row - kLandH, kLandH * sizeof(uint16_t));
            } else {
                const uint16_t *col = s_land_cols[sx - sx_base];
                uint16_t *d = dst_row;
                for (int i = 0; i < SNES_HEIGHT; i += 4) {
                    uint16_t p0 = col[i + 0];
                    uint16_t p1 = col[i + 1];
                    uint16_t p2 = col[i + 2];
                    uint16_t p3 = col[i + 3];
                    d[0] = p0;
                    d[1] = p0;
                    d[2] = p1;
                    d[3] = p2;
                    d[4] = p2;
                    d[5] = p3;
                    d[6] = p3;
                    d += 7;
                }
                prev_sx = sx;
            }
            dst_row += kLandH;
        }

        int py0 = kLandPyStart + py_off;
        emu_hal::display_draw_bitmap(kLandPxStart, py0,
                                     kLandPxStart + kLandH, py0 + kLandSlicePy, out);
    }
}

void video_task_fn(void *)
{
    while (s_running.load(std::memory_order_acquire)) {
        ulTaskNotifyTake(pdTRUE, pdMS_TO_TICKS(50));
        if (!s_running.load(std::memory_order_acquire)) break;

        // Limpeza de tela sempre no Core 1 (mesmo core da ISR do SPI2)
        if (s_clear_screen_req.load(std::memory_order_acquire)) {
            s_video_busy.store(true, std::memory_order_release);
            emu_hal::display_clear_black();
            s_video_busy.store(false, std::memory_order_release);
            s_clear_screen_req.store(false, std::memory_order_release);
            continue;
        }

        int idx = s_blit_idx.load(std::memory_order_acquire);
        if (idx < 0 || idx > 1) continue;

        if (s_paused.load(std::memory_order_acquire)) {
            s_blit_idx.store(-1, std::memory_order_release);
            continue;
        }

        s_video_busy.store(true, std::memory_order_release);
        if (s_snes_fb[idx] && s_dma_buf[0] && s_dma_buf[1]) {
            if (s_landscape.load(std::memory_order_relaxed)) {
                snes_blit_landscape(s_snes_fb[idx]);
            } else {
                snes_blit_portrait(s_snes_fb[idx]);
            }
        }
        s_video_busy.store(false, std::memory_order_release);
        s_blit_idx.store(-1, std::memory_order_release);
    }

    s_clear_screen_req.store(false, std::memory_order_release);
    s_video_busy.store(false, std::memory_order_release);
    s_blit_idx.store(-1, std::memory_order_release);
    emu_hal::display_wait_flush();
    s_video_task = nullptr;
    vTaskDelete(nullptr);
}

// ============================================================
// SINCRONIZACAO DE PAUSA E ORIENTACAO (CORE 0 <-> CORE 1)
// ============================================================
void pause_emu_sync(void)
{
    s_paused.store(true, std::memory_order_release);
    if (s_emu_task) {
        int waited = 0;
        while (!s_emu_is_paused.load(std::memory_order_acquire) && waited < 600) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
        if (waited >= 600) {
            ESP_LOGW(kTag, "Timeout aguardando emu_task pausar");
        }
    }
    if (s_video_task) {
        int waited = 0;
        while ((s_video_busy.load(std::memory_order_acquire) ||
                s_blit_idx.load(std::memory_order_acquire) >= 0) && waited < 400) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
    }
    emu_hal::display_wait_flush();
}

void apply_orientation_surface(bool landscape, bool lvgl_already_paused)
{
    s_landscape.store(landscape, std::memory_order_relaxed);
    if (landscape) {
        if (!lvgl_already_paused) {
            emu_hal::display_pause_lvgl(true);
        }
        if (s_video_task) {
            s_clear_screen_req.store(true, std::memory_order_release);
            xTaskNotifyGive(s_video_task);
            int waited = 0;
            while (s_clear_screen_req.load(std::memory_order_acquire) && waited < 400) {
                vTaskDelay(pdMS_TO_TICKS(5));
                waited += 5;
            }
        }
    } else {
        if (lvgl_already_paused) {
            emu_hal::display_pause_lvgl(false);
        }
        if (emu_hal::display_lock(300)) {
            if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
            if (s_scr_play) lv_obj_invalidate(s_scr_play);
            emu_hal::display_unlock();
        }
        vTaskDelay(pdMS_TO_TICKS(35));
        emu_hal::display_pause_lvgl(true);
    }
}

void set_pause_status(const char *msg)
{
    if (s_lbl_status) lv_label_set_text(s_lbl_status, msg);
}

void resume_game_from_pause(void)
{
    if (!emu_hal::display_lock(300)) return;
    if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
    emu_hal::display_unlock();

    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    emu_hal::ext_pad_set_status("SNES", false);
    s_paused.store(false, std::memory_order_release);
}

void open_pause_menu(void)
{
    pause_emu_sync();
    save_sram_file(false);
    emu_hal::ext_pad_set_status("SNES", true);

    emu_hal::display_pause_lvgl(false);
    if (emu_hal::display_lock(300)) {
        if (s_lbl_vol) {
            int v = s_volume_pct.load();
            lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", v);
        }
        update_pause_ctrl_label();
        set_pause_status("Jogo pausado");
        if (s_pause_ov) lv_obj_remove_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
        if (s_scr_play) lv_obj_invalidate(s_scr_play);
        emu_hal::display_unlock();
    }
}

// ============================================================
// TASKS: TOUCH + ESP-NOW (CORE 0) E EMULACAO + AUDIO (CORE 1)
// ============================================================
void input_poll_task_fn(void *)
{
    EmuTouchPoint pts[5];
    bool prev_menu     = false;
    bool prev_ext_menu = false;

    while (s_running.load(std::memory_order_relaxed)) {
        if (emu_hal::poll_menu_hw_button()) {
            s_menu_req.store(true);
        }

        uint16_t ext = emu_hal::ext_pad_get_buttons();
        bool ext_menu = (ext & APT_BTN_MENU) != 0;
        if (ext_menu && !prev_ext_menu) {
            s_menu_req.store(true);
        }
        prev_ext_menu = ext_menu;

        if (s_paused.load(std::memory_order_relaxed)) {
            s_pad_state.store(0);
            prev_menu = false;
            vTaskDelay(pdMS_TO_TICKS(25));
            continue;
        }

        uint32_t mask = 0;
        if (ext & APT_BTN_UP)     mask |= SNES_UP_MASK;
        if (ext & APT_BTN_DOWN)   mask |= SNES_DOWN_MASK;
        if (ext & APT_BTN_LEFT)   mask |= SNES_LEFT_MASK;
        if (ext & APT_BTN_RIGHT)  mask |= SNES_RIGHT_MASK;
        if (ext & APT_BTN_A)      mask |= SNES_A_MASK;
        if (ext & APT_BTN_B)      mask |= SNES_B_MASK;
        if (ext & APT_BTN_X)      mask |= SNES_X_MASK;
        if (ext & APT_BTN_Y)      mask |= SNES_Y_MASK;
        if (ext & APT_BTN_L)      mask |= SNES_TL_MASK;
        if (ext & APT_BTN_R)      mask |= SNES_TR_MASK;
        if (ext & APT_BTN_START)  mask |= SNES_START_MASK;
        if (ext & APT_BTN_SELECT) mask |= SNES_SELECT_MASK;

        bool menu_hit = false;

        if (!s_landscape.load(std::memory_order_relaxed)) {
            uint8_t n = emu_hal::touch_read_multi(pts, 5);
            for (uint8_t i = 0; i < n; i++) {
                int tx = pts[i].x;
                int ty = pts[i].y;

                if (ty < 44) {
                    if (tx < 102)       mask |= SNES_TL_MASK;
                    else if (tx < 168)  mask |= SNES_SELECT_MASK;
                    else if (tx <= 242) menu_hit = true;
                    else if (tx < 308)  mask |= SNES_START_MASK;
                    else                mask |= SNES_TR_MASK;
                    continue;
                }

                if (ty >= 328) {
                    if (tx < 195) {
                        int dx = tx - 98;
                        int dy = ty - 416;
                        if (dx < -18)      mask |= SNES_LEFT_MASK;
                        else if (dx > 18)  mask |= SNES_RIGHT_MASK;
                        if (dy < -18)      mask |= SNES_UP_MASK;
                        else if (dy > 18)  mask |= SNES_DOWN_MASK;
                    } else {
                        auto near = [&](int cx, int cy, int r2) {
                            int dx = tx - cx;
                            int dy = ty - cy;
                            return (dx * dx + dy * dy) <= r2;
                        };
                        constexpr int kHitR2 = 34 * 34;
                        if (near(302, 370, kHitR2)) mask |= SNES_X_MASK;
                        if (near(256, 412, kHitR2)) mask |= SNES_Y_MASK;
                        if (near(348, 412, kHitR2)) mask |= SNES_A_MASK;
                        if (near(302, 454, kHitR2)) mask |= SNES_B_MASK;
                    }
                }
            }
        }

        if (menu_hit && !prev_menu) {
            s_menu_req.store(true);
        }
        prev_menu = menu_hit;
        s_pad_state.store(mask, std::memory_order_relaxed);
        vTaskDelay(pdMS_TO_TICKS(s_landscape.load(std::memory_order_relaxed) ? 16 : 12));
    }

    s_pad_state.store(0);
    s_input_task = nullptr;
    vTaskDelete(nullptr);
}

inline int16_t IRAM_ATTR apply_soft_gain(int16_t sample, int32_t gain_q8)
{
    int32_t s = (static_cast<int32_t>(sample) * gain_q8) >> 8;
    constexpr int32_t kKnee = 22000;
    constexpr int32_t kHead = 32767 - kKnee; // 10767

    if (s > kKnee) {
        int32_t e = s - kKnee;
        s = kKnee + (e * kHead) / (e + kHead);
    } else if (s < -kKnee) {
        int32_t e = -s - kKnee;
        s = -(kKnee + (e * kHead) / (e + kHead));
    }
    return static_cast<int16_t>(s);
}

void emu_task_fn(void *)
{
    const int fps          = (Memory.ROMFramesPerSecond == 50) ? 50 : 60;
    const int64_t kFrameUs = (fps == 50) ? 20000LL : 16667LL;
    const int audio_frames = static_cast<int>(kAudioRate / fps); // 368 (NTSC) ou 441 (PAL)

    int     write_idx         = 0;
    int64_t next_frame_us     = esp_timer_get_time();
    int64_t last_save_us      = next_frame_us;
    int64_t stat_start_us     = next_frame_us;
    int64_t stat_skip_us      = 0;
    int64_t stat_draw_us      = 0;
    int64_t stat_aud_us       = 0;
    int     stat_skip_frames  = 0;
    int     stat_drawn_frames = 0;
    int     consecutive_skips = 0;
    uint32_t yield_ctr        = 0;

    while (s_running.load(std::memory_order_acquire)) {
        if (s_paused.load(std::memory_order_acquire)) {
            s_emu_is_paused.store(true, std::memory_order_release);
            vTaskDelay(pdMS_TO_TICKS(15));
            next_frame_us = esp_timer_get_time();
            stat_start_us = next_frame_us;
            stat_skip_us = stat_draw_us = stat_aud_us = 0;
            stat_skip_frames = stat_drawn_frames = 0;
            continue;
        }
        s_emu_is_paused.store(false, std::memory_order_release);

        if (s_reset_req.exchange(false, std::memory_order_acq_rel)) {
            S9xReset();
            next_frame_us = esp_timer_get_time();
        }

        // 1. Frameskip dinamico (teto de 4 skips p/ segurar 60 fps reais)
        int64_t t0 = esp_timer_get_time();
        bool video_ready = (s_blit_idx.load(std::memory_order_acquire) < 0);
        bool behind      = (t0 > next_frame_us + 2500);
        bool draw_frame  = video_ready && (!behind || consecutive_skips >= 4);

        if (draw_frame) {
            consecutive_skips = 0;
        } else {
            consecutive_skips++;
        }

        // 2. Executa 1 frame do SNES
        IPPU.RenderThisFrame = draw_frame;
        GFX.Screen = reinterpret_cast<decltype(GFX.Screen)>(s_snes_fb[write_idx]);
        S9xMainLoop();
        int64_t t1 = esp_timer_get_time();

        // 3. Entrega framebuffer pronto para o Core 1 blitar em paralelo
        if (draw_frame && s_video_task) {
            s_blit_idx.store(write_idx, std::memory_order_release);
            xTaskNotifyGive(s_video_task);
            write_idx ^= 1;
            stat_draw_us += (t1 - t0);
            stat_drawn_frames++;
        } else {
            stat_skip_us += (t1 - t0);
            stat_skip_frames++;
        }

        // 4. Mixagem SPC700 + boost 6.0x com soft-clipper suave
        int vol = s_volume_pct.load(std::memory_order_relaxed);
        if (s_audio_on.load(std::memory_order_relaxed) && vol > 0 && s_audio_buf) {
            const int sample_count = audio_frames * 2;
            S9xMixSamples(s_audio_buf, sample_count);
            const int32_t gain_q8 = (vol * 6 * 256) / 100; // 100% = 6.0x c/ soft-clipper
            for (int i = 0; i < sample_count; i++) {
                s_audio_buf[i] = apply_soft_gain(s_audio_buf[i], gain_q8);
            }
            emu_hal::audio_write(s_audio_buf,
                                 static_cast<size_t>(sample_count) * sizeof(int16_t),
                                 25);
        }
        int64_t t2 = esp_timer_get_time();
        stat_aud_us += (t2 - t1);

        int total_frames = stat_skip_frames + stat_drawn_frames;
        if (t2 - stat_start_us >= 3000000LL) {
            int64_t elapsed_ms = (t2 - stat_start_us) / 1000;
            if (elapsed_ms > 0 && total_frames > 0) {
                double skip_ms = stat_skip_frames  ? static_cast<double>(stat_skip_us) / (stat_skip_frames * 1000.0)  : 0.0;
                double draw_ms = stat_drawn_frames ? static_cast<double>(stat_draw_us) / (stat_drawn_frames * 1000.0) : 0.0;
                double aud_ms  = static_cast<double>(stat_aud_us) / (total_frames * 1000.0);
                ESP_LOGI(kTag, "Perf: sim=%d fps, draw=%d fps, skip=%.1f ms, draw=%.1f ms, aud=%.1f ms (land=%d)",
                         static_cast<int>((total_frames * 1000LL) / elapsed_ms),
                         static_cast<int>((stat_drawn_frames * 1000LL) / elapsed_ms),
                         skip_ms, draw_ms, aud_ms,
                         s_landscape.load() ? 1 : 0);
            }
            stat_start_us = t2;
            stat_skip_us = stat_draw_us = stat_aud_us = 0;
            stat_skip_frames = stat_drawn_frames = 0;
        }

        // 5. Pacing + auto-save periodico de SRAM (30 s)
        next_frame_us += kFrameUs;
        if (t2 - last_save_us >= 30000000LL) {
            save_sram_file(false);
            last_save_us = t2;
        }

        int64_t rem_us = next_frame_us - t2;
        if (rem_us > 1500) {
            vTaskDelay(pdMS_TO_TICKS(static_cast<uint32_t>(rem_us / 1000)));
            yield_ctr = 0;
        } else {
            if (rem_us < -kFrameUs * 4) {
                next_frame_us = t2;
            }
            if (s_menu_req.load(std::memory_order_relaxed) || (++yield_ctr & 1U) == 0) {
                vTaskDelay(1);
            }
        }
    }

    s_emu_is_paused.store(true, std::memory_order_release);
    s_emu_task = nullptr;
    vTaskDelete(nullptr);
}

// ============================================================
// UI LVGL: TELA DE ROMS + TELA DE JOGO + MENU DE PAUSA
// ============================================================
void make_pill_visual(lv_obj_t *parent, int x, int y, int w, int h, const char *txt, uint32_t col)
{
    lv_obj_t *box = lv_obj_create(parent);
    lv_obj_set_pos(box, x, y);
    lv_obj_set_size(box, w, h);
    lv_obj_set_style_radius(box, h / 2, 0);
    lv_obj_set_style_bg_color(box, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(box, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(box, 1, 0);
    lv_obj_set_style_pad_all(box, 0, 0);
    lv_obj_clear_flag(box, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(box);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void make_round_visual(lv_obj_t *parent, int cx, int cy, int diam, const char *txt, uint32_t col, uint32_t border)
{
    lv_obj_t *btn = lv_obj_create(parent);
    lv_obj_set_pos(btn, cx - diam / 2, cy - diam / 2);
    lv_obj_set_size(btn, diam, diam);
    lv_obj_set_style_radius(btn, LV_RADIUS_CIRCLE, 0);
    lv_obj_set_style_bg_color(btn, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(btn, lv_color_hex(border), 0);
    lv_obj_set_style_border_width(btn, 2, 0);
    lv_obj_set_style_pad_all(btn, 0, 0);
    lv_obj_clear_flag(btn, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(btn);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_16, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void build_menu_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_menu;
    s_scr_menu = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_menu, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_menu, LV_OBJ_FLAG_SCROLLABLE);

    lv_obj_t *hdr = lv_label_create(s_scr_menu);
    lv_label_set_text(hdr, "Super Nintendo Emu");
    lv_obj_set_style_text_font(hdr, &lv_font_montserrat_20, 0);
    lv_obj_set_style_text_color(hdr, lv_color_hex(0xA855F7), 0);
    lv_obj_align(hdr, LV_ALIGN_TOP_MID, 0, 12);

    s_lbl_menu_sub = lv_label_create(s_scr_menu);
    lv_obj_set_style_text_font(s_lbl_menu_sub, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(s_lbl_menu_sub, lv_color_hex(0x94A3B8), 0);
    lv_obj_align(s_lbl_menu_sub, LV_ALIGN_TOP_MID, 0, 38);

    lv_obj_t *b_ctrl = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_ctrl, 24, 62);
    lv_obj_set_size(b_ctrl, 186, 36);
    lv_obj_set_style_radius(b_ctrl, 10, 0);
    lv_obj_set_style_bg_color(b_ctrl, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_shadow_width(b_ctrl, 0, 0);
    lv_obj_add_event_cb(b_ctrl, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_set_enabled(!emu_hal::ext_pad_is_enabled());
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_ctrl = lv_label_create(b_ctrl);
    lv_obj_set_style_text_font(s_lbl_menu_ctrl, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_ctrl);

    lv_obj_t *b_pair = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_pair, 220, 62);
    lv_obj_set_size(b_pair, 166, 36);
    lv_obj_set_style_radius(b_pair, 10, 0);
    lv_obj_set_style_bg_color(b_pair, lv_color_hex(0x7E22CE), 0);
    lv_obj_set_style_shadow_width(b_pair, 0, 0);
    lv_obj_add_event_cb(b_pair, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_start_pairing(15000);
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_pair = lv_label_create(b_pair);
    lv_obj_set_style_text_font(s_lbl_menu_pair, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_pair);

    update_menu_ctrl_labels();

    lv_obj_t *list = lv_obj_create(s_scr_menu);
    lv_obj_set_size(list, 376, 326);
    lv_obj_align(list, LV_ALIGN_TOP_MID, 0, 106);
    lv_obj_set_style_bg_opa(list, LV_OPA_TRANSP, 0);
    lv_obj_set_style_border_width(list, 0, 0);
    lv_obj_set_style_pad_all(list, 4, 0);
    lv_obj_set_style_pad_row(list, 8, 0);
    lv_obj_set_flex_flow(list, LV_FLEX_FLOW_COLUMN);

    if (s_roms.empty()) {
        lv_obj_t *hint = lv_label_create(list);
        lv_label_set_text(hint,
            "Nenhuma ROM .sfc/.smc encontrada.\n"
            "Copie jogos para /sdcard/roms/snes/ pelo Web Server.");
        lv_obj_set_style_text_font(hint, &lv_font_montserrat_16, 0);
        lv_obj_set_style_text_color(hint, lv_color_hex(0x94A3B8), 0);
        lv_label_set_long_mode(hint, LV_LABEL_LONG_WRAP);
        lv_obj_set_width(hint, 352);
    } else {
        for (size_t i = 0; i < s_roms.size(); i++) {
            lv_obj_t *btn = lv_button_create(list);
            lv_obj_set_size(btn, lv_pct(100), 48);
            lv_obj_set_style_radius(btn, 12, 0);
            lv_obj_set_style_bg_color(btn, lv_color_hex(0x111827), 0);
            lv_obj_set_style_border_color(btn, lv_color_hex(0x1E293B), 0);
            lv_obj_set_style_border_width(btn, 1, 0);
            lv_obj_set_user_data(btn, reinterpret_cast<void *>(i));
            lv_obj_add_event_cb(btn, [](lv_event_t *e) {
                auto idx = reinterpret_cast<size_t>(
                    lv_obj_get_user_data(static_cast<lv_obj_t *>(lv_event_get_target(e))));
                emu_hal::haptic_click();
                s_launch_idx.store(static_cast<int>(idx));
            }, LV_EVENT_CLICKED, nullptr);

            lv_obj_t *l = lv_label_create(btn);
            lv_label_set_text(l, s_roms[i].display_name.c_str());
            lv_obj_set_style_text_font(l, &lv_font_montserrat_16, 0);
            lv_obj_set_style_text_color(l, lv_color_white(), 0);
            lv_label_set_long_mode(l, LV_LABEL_LONG_DOT);
            lv_obj_set_width(l, 336);
            lv_obj_align(l, LV_ALIGN_LEFT_MID, 6, 0);
        }
    }

    lv_obj_t *btn_exit = lv_button_create(s_scr_menu);
    lv_obj_set_size(btn_exit, 316, 44);
    lv_obj_align(btn_exit, LV_ALIGN_BOTTOM_MID, 0, -24);
    lv_obj_set_style_radius(btn_exit, 12, 0);
    lv_obj_set_style_bg_color(btn_exit, lv_color_hex(0x334155), 0);
    lv_obj_add_event_cb(btn_exit, [](lv_event_t *) {
        s_exit_factory.store(true);
    }, LV_EVENT_CLICKED, nullptr);
    lv_obj_t *el = lv_label_create(btn_exit);
    lv_label_set_text(el, LV_SYMBOL_LEFT " Voltar ao Factory OS");
    lv_obj_set_style_text_font(el, &lv_font_montserrat_16, 0);
    lv_obj_center(el);

    lv_screen_load(s_scr_menu);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

void build_play_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_play;
    s_scr_play = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_play, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_play, LV_OBJ_FLAG_SCROLLABLE);

    lv_obj_t *frame = lv_obj_create(s_scr_play);
    lv_obj_set_pos(frame, kVideoX - 2, kVideoY - 2);
    lv_obj_set_size(frame, kDstW + 4, kDstH + 4);
    lv_obj_set_style_bg_color(frame, lv_color_black(), 0);
    lv_obj_set_style_border_color(frame, lv_color_hex(0x334155), 0);
    lv_obj_set_style_border_width(frame, 1, 0);
    lv_obj_set_style_radius(frame, 0, 0);
    lv_obj_clear_flag(frame, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    make_pill_visual(s_scr_play,  48, 10, 52, 28, "L",    0x334155);
    make_pill_visual(s_scr_play, 105, 10, 60, 28, "SEL",  0x1E293B);
    make_pill_visual(s_scr_play, 170, 10, 70, 28, "MENU", 0x7E22CE);
    make_pill_visual(s_scr_play, 245, 10, 60, 28, "STA",  0x1E293B);
    make_pill_visual(s_scr_play, 310, 10, 52, 28, "R",    0x334155);

    lv_obj_t *dp_h = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_h, 98 - 62, 416 - 21);
    lv_obj_set_size(dp_h, 124, 42);
    lv_obj_set_style_radius(dp_h, 8, 0);
    lv_obj_set_style_bg_color(dp_h, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_h, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_h, 2, 0);
    lv_obj_clear_flag(dp_h, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *dp_v = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_v, 98 - 21, 416 - 62);
    lv_obj_set_size(dp_v, 42, 124);
    lv_obj_set_style_radius(dp_v, 8, 0);
    lv_obj_set_style_bg_color(dp_v, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_v, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_v, 2, 0);
    lv_obj_clear_flag(dp_v, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    make_round_visual(s_scr_play, 302, 370, 50, "X", 0x2563EB, 0x93C5FD);
    make_round_visual(s_scr_play, 256, 412, 50, "Y", 0x16A34A, 0x86EFAC);
    make_round_visual(s_scr_play, 348, 412, 50, "A", 0xDC2626, 0xFCA5A5);
    make_round_visual(s_scr_play, 302, 454, 50, "B", 0xD97706, 0xFDE68A);

    s_pause_ov = lv_obj_create(s_scr_play);
    lv_obj_set_size(s_pause_ov, 350, 416);
    lv_obj_center(s_pause_ov);
    lv_obj_set_style_bg_color(s_pause_ov, lv_color_hex(0x0F172A), 0);
    lv_obj_set_style_border_color(s_pause_ov, lv_color_hex(0xA855F7), 0);
    lv_obj_set_style_border_width(s_pause_ov, 2, 0);
    lv_obj_set_style_radius(s_pause_ov, 18, 0);
    lv_obj_set_style_pad_all(s_pause_ov, 10, 0);
    lv_obj_set_style_pad_row(s_pause_ov, 6, 0);
    lv_obj_set_flex_flow(s_pause_ov, LV_FLEX_FLOW_COLUMN);
    lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);

    s_lbl_status = lv_label_create(s_pause_ov);
    lv_label_set_text(s_lbl_status, "Jogo pausado");
    lv_obj_set_style_text_font(s_lbl_status, &lv_font_montserrat_16, 0);
    lv_obj_set_style_text_color(s_lbl_status, lv_color_hex(0xC084FC), 0);

    auto add_pbtn = [&](const char *txt, uint32_t col, lv_event_cb_t cb) -> lv_obj_t * {
        lv_obj_t *b = lv_button_create(s_pause_ov);
        lv_obj_set_size(b, lv_pct(100), 36);
        lv_obj_set_style_radius(b, 10, 0);
        lv_obj_set_style_bg_color(b, lv_color_hex(col), 0);
        lv_obj_set_style_shadow_width(b, 0, 0);
        lv_obj_add_event_cb(b, cb, LV_EVENT_CLICKED, nullptr);
        lv_obj_t *l = lv_label_create(b);
        lv_label_set_text(l, txt);
        lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
        lv_obj_center(l);
        return l;
    };

    add_pbtn("Continuar", 0x059669, [](lv_event_t *) {
        s_resume_req.store(true);
    });

    s_lbl_vol = add_pbtn("Volume: 75%", 0x1E293B, [](lv_event_t *) {
        int v = (s_volume_pct.load() + 25) % 125;
        s_volume_pct.store(v);
        s_audio_on.store(v > 0);
        if (s_lbl_vol) lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", v);
    });

    s_lbl_pause_ctrl = add_pbtn("Ctrl Ext: Parear", 0x7E22CE, [](lv_event_t *) {
        emu_hal::ext_pad_start_pairing(15000);
        update_pause_ctrl_label();
        set_pause_status("Aguardando controle (15s)...");
    });

    add_pbtn("Salvar Estado", 0x0284C7, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(S9xSaveState(p.c_str()) ? "Estado salvo!" : "Falha ao salvar");
    });

    add_pbtn("Carregar Estado", 0x4F46E5, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(S9xLoadState(p.c_str()) ? "Estado carregado!" : "Sem estado salvo");
    });

    add_pbtn("Resetar Jogo", 0x475569, [](lv_event_t *) {
        s_reset_req.store(true);
        s_resume_req.store(true);
    });

    add_pbtn("Trocar ROM", 0x92400E, [](lv_event_t *) {
        s_exit_game.store(true);
    });

    add_pbtn("Voltar ao Factory OS", 0x991B1B, [](lv_event_t *) {
        s_exit_game.store(true);
        s_exit_factory.store(true);
    });

    lv_screen_load(s_scr_play);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

// ============================================================
// CICLO DE VIDA DA SESSAO DE JOGO
// ============================================================
void stop_game_session(void)
{
    s_running.store(false, std::memory_order_release);
    s_paused.store(false, std::memory_order_release);
    if (s_video_task) xTaskNotifyGive(s_video_task);

    while (s_emu_task || s_video_task || s_input_task) {
        vTaskDelay(pdMS_TO_TICKS(15));
    }

    emu_hal::display_pause_lvgl(false);
    emu_hal::audio_stop();

    if (s_snes_inited) {
        save_sram_file(false);
        S9xDeinitGFX();
        S9xDeinitAPU();
        S9xDeinitMemory();
        S9xDeinitDisplay();
        s_snes_inited = false;
    }

    s_landscape.store(false, std::memory_order_relaxed);
    emu_hal::ext_pad_set_status("SNES", true);
}

bool start_game_session(const RomEntry &rom)
{
    s_cur_rom_base = rom.display_name;
    s_exit_game.store(false);
    s_menu_req.store(false);
    s_resume_req.store(false);
    s_reset_req.store(false);
    s_emu_is_paused.store(false);
    s_video_busy.store(false);
    s_blit_idx.store(-1);
    s_pad_state.store(0);
    s_clear_screen_req.store(false);

    for (int i = 0; i < 2; i++) {
        if (!s_snes_fb[i]) {
            s_snes_fb[i] = static_cast<uint16_t *>(
                heap_caps_calloc(SNES_WIDTH * SNES_HEIGHT_EXTENDED, sizeof(uint16_t),
                                 MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
        } else {
            memset(s_snes_fb[i], 0, static_cast<size_t>(SNES_WIDTH * SNES_HEIGHT_EXTENDED) * sizeof(uint16_t));
        }
    }
    if (!s_audio_buf) {
        s_audio_buf = static_cast<int16_t *>(
            heap_caps_calloc(kMaxAudioFrames * 2, sizeof(int16_t),
                             MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    }
    for (int i = 0; i < 2; i++) {
        if (!s_dma_buf[i]) {
            s_dma_buf[i] = static_cast<uint16_t *>(
                heap_caps_calloc(kDstW * kSliceDstH, sizeof(uint16_t),
                                 MALLOC_CAP_DMA | MALLOC_CAP_INTERNAL));
        }
    }
    if (!s_snes_fb[0] || !s_snes_fb[1] || !s_audio_buf || !s_dma_buf[0] || !s_dma_buf[1]) {
        ESP_LOGE(kTag, "Memoria insuficiente para buffers de video/audio");
        return false;
    }

    init_portrait_ymap();

    // Configura Snes9x priorizando fluidez (sem Echo nem interpolacao gaussiana na APU)
    memset(&Settings, 0, sizeof(Settings));
    Settings.CyclesPercentage   = 100;
    Settings.Shutdown           = true;
    Settings.APUEnabled         = true;
    Settings.NextAPUEnabled     = true;
    Settings.H_Max              = SNES_CYCLES_PER_SCANLINE;
    Settings.FrameTimePAL       = 20000;
    Settings.FrameTimeNTSC      = 16667;
    Settings.ControllerOption   = SNES_JOYPAD;
    Settings.HBlankStart        = (256 * Settings.H_Max) / SNES_HCOUNTER_MAX;
    Settings.SoundPlaybackRate  = kAudioRate;
    Settings.SoundInputRate     = kAudioRate;
    Settings.DisableSoundEcho   = true;
    Settings.InterpolatedSound  = false;

    if (!S9xInitDisplay() || !S9xInitMemory() || !S9xInitAPU() ||
        !S9xInitSound(0, 0) || !S9xInitGFX()) {
        ESP_LOGE(kTag, "Falha ao inicializar subsistemas Snes9x");
        S9xDeinitGFX();
        S9xDeinitAPU();
        S9xDeinitMemory();
        return false;
    }
    s_snes_inited = true;

    if (!LoadROM(rom.full_path.c_str())) {
        ESP_LOGE(kTag, "LoadROM falhou: %s", rom.full_path.c_str());
        S9xDeinitGFX();
        S9xDeinitAPU();
        S9xDeinitMemory();
        s_snes_inited = false;
        return false;
    }

    S9xSetPlaybackRate(Settings.SoundPlaybackRate);
    load_sram_file();

    emu_hal::audio_start(kAudioRate);

    build_play_screen();
    emu_hal::ext_pad_set_status("SNES", false);

    s_paused.store(true, std::memory_order_release);
    s_running.store(true, std::memory_order_release);

    // Core 1 exclusivo p/ display/QSPI (mesmo core da ISR SPI2 e LVGL); Core 0 p/ emulacao e input
    BaseType_t ok_inp = xTaskCreatePinnedToCore(input_poll_task_fn, "snes_input", 3072, nullptr, 6, &s_input_task, 0);
    BaseType_t ok_vid = xTaskCreatePinnedToCore(video_task_fn,      "snes_video", 4096, nullptr, 5, &s_video_task, 1);
    BaseType_t ok_emu = xTaskCreatePinnedToCore(emu_task_fn,        "snes_emu",   8192, nullptr, 4, &s_emu_task,   0);

    if (ok_inp != pdPASS || ok_vid != pdPASS || ok_emu != pdPASS) {
        ESP_LOGE(kTag, "Falha ao criar tasks (inp=%d vid=%d emu=%d, livre=%u B)",
                 (int)ok_inp, (int)ok_vid, (int)ok_emu,
                 (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL));
        stop_game_session();
        return false;
    }

    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    s_paused.store(false, std::memory_order_release);

    ESP_LOGI(kTag, "SNES rodando: %s (%d Hz, land=%d, interno_livre=%u B)",
             rom.display_name.c_str(),
             static_cast<int>(Memory.ROMFramesPerSecond),
             s_landscape.load() ? 1 : 0,
             (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL));
    return true;
}

} // namespace

// ============================================================
// CALLBACKS EXIGIDOS PELO SNES9X (extern "C")
// ============================================================
extern "C" bool S9xInitDisplay(void)
{
    GFX.Pitch  = SNES_WIDTH * 2;
    GFX.ZPitch = SNES_WIDTH;

    size_t sub_sz = static_cast<size_t>(GFX.Pitch * SNES_HEIGHT_EXTENDED);
    size_t z_sz   = static_cast<size_t>(GFX.ZPitch * SNES_HEIGHT_EXTENDED);

    if (!s_subscreen) {
        s_subscreen = static_cast<uint8_t *>(
            heap_caps_calloc(1, sub_sz, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    } else {
        memset(s_subscreen, 0, sub_sz);
    }

    if (!s_zbuffer) {
        s_zbuffer = static_cast<uint8_t *>(
            heap_caps_calloc(1, z_sz, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    } else {
        memset(s_zbuffer, 0, z_sz);
    }

    if (!s_subzbuffer) {
        s_subzbuffer = static_cast<uint8_t *>(
            heap_caps_calloc(1, z_sz, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    } else {
        memset(s_subzbuffer, 0, z_sz);
    }

    GFX.Screen     = reinterpret_cast<decltype(GFX.Screen)>(s_snes_fb[0]);
    GFX.SubScreen  = reinterpret_cast<decltype(GFX.SubScreen)>(s_subscreen);
    GFX.ZBuffer    = reinterpret_cast<decltype(GFX.ZBuffer)>(s_zbuffer);
    GFX.SubZBuffer = reinterpret_cast<decltype(GFX.SubZBuffer)>(s_subzbuffer);

    return GFX.Screen && GFX.SubScreen && GFX.ZBuffer && GFX.SubZBuffer;
}

extern "C" void S9xDeinitDisplay(void)
{
}

extern "C" uint32_t S9xReadJoypad(int32_t port)
{
    if (port != 0) return 0;
    return s_pad_state.load(std::memory_order_relaxed);
}

extern "C" bool S9xReadMousePosition(int32_t, int32_t *, int32_t *, uint32_t *)
{
    return false;
}

extern "C" bool S9xReadSuperScopePosition(int32_t *, int32_t *, uint32_t *)
{
    return false;
}

extern "C" bool JustifierOffscreen(void)
{
    return true;
}

extern "C" void JustifierButtons(uint32_t *)
{
}

// ============================================================
// ENTRY POINT
// ============================================================
extern "C" void app_main(void)
{
    emu_hal::arm_factory_fallback_boot();

    ESP_LOGI(kTag, "Iniciando apt_snes...");
    if (!emu_hal::init()) {
        emu_hal::reboot_to_factory();
    }
    emu_hal::ext_pad_set_status("SNES", true);

    apt_splash::SplashScreen splash;
    if (emu_hal::display_lock(500)) {
        splash.show({
            .app_id          = "snes",
            .title           = "Super Nintendo",
            .subtitle        = "Snes9x 16-bit",
            .fallback_symbol = LV_SYMBOL_PLAY,
            .accent_hex      = 0xA855F7,
            .min_duration_ms = 1300,
        });
        emu_hal::display_unlock();
    }

    scan_roms();
    splash.waitRemaining();
    build_menu_screen();
    if (emu_hal::display_lock(300)) {
        splash.cleanup();
        emu_hal::display_unlock();
    }

    int ui_ticks = 0;

    while (true) {
        if (s_exit_factory.load() && !s_running.load()) {
            emu_hal::reboot_to_factory();
        }

        int launch = s_launch_idx.exchange(-1);
        if (launch >= 0 && launch < static_cast<int>(s_roms.size())) {
            if (!start_game_session(s_roms[launch])) {
                emu_hal::display_pause_lvgl(false);
                build_menu_screen();
            }
        }

        if (s_running.load()) {
            if (s_menu_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
                else                 open_pause_menu();
            }

            if (s_resume_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
            }

            if (!s_paused.load()) {
                bool want_land = emu_hal::ext_pad_is_connected();
                if (want_land != s_landscape.load(std::memory_order_relaxed)) {
                    ESP_LOGI(kTag, "Alternando orientacao -> land=%d", want_land ? 1 : 0);
                    pause_emu_sync();
                    apply_orientation_surface(want_land, true);
                    s_paused.store(false, std::memory_order_release);
                }
            }

            if (s_exit_game.exchange(false)) {
                stop_game_session();
                if (s_exit_factory.load()) {
                    emu_hal::reboot_to_factory();
                }
                scan_roms();
                build_menu_screen();
            }
        } else if ((++ui_ticks % 16) == 0) {
            if (emu_hal::display_lock(50)) {
                update_menu_ctrl_labels();
                emu_hal::display_unlock();
            }
            emu_hal::ext_pad_set_status("SNES", true);
        }

        vTaskDelay(pdMS_TO_TICKS(30));
    }
}

use std::fs;
use std::mem::offset_of;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

use pengvin_mod::actions::{ActionId, KeyChord};
use pengvin_mod::config::ConfigId;
use pengvin_mod::events::{FileWatcher, PATH_DSTORAGE, PLAN_SKIP, ReadInfo, ReadPlan};
use pengvin_mod::input::{MOD_CTRL, MOD_SHIFT};
use pengvin_mod::{Host, LogLevel, NativeMod, Utf8, declare_mod};

const VK_F8: u8 = 0x77;
const MODEL_UNO_BLISTA2: u64 = 0x2C2A_ED8C_DC20_8C27;
const H_PLAYER_PED_ID: u64 = 0x6471_F11F_F69D_8A77;
const H_GET_ENTITY_COORDS: u64 = 0x6C66_0BB2_5792_A0F9;
const H_GET_ENTITY_HEADING: u64 = 0x91D0_AAF8_3DCF_226A;
const H_GET_VEHICLE_PED_IS_USING: u64 = 0xE5D1_5782_9F6B_52FE;
const H_GET_CLOSEST_VEHICLE: u64 = 0xC9BA_E7E4_AD0B_A2FC;
const H_DOES_ENTITY_EXIST: u64 = 0xD1F0_E988_2BD4_2914;
const H_GET_ENTITY_MODEL: u64 = 0x6DEF_2C9A_2589_560C;
const H_GET_GAMEPLAY_CAM_ROT: u64 = 0xA7D6_A859_FDAD_2D4A;
const JOAAT_BLISTA2: u32 = 0x3DEE_5EDA;
const H_SET_VEHICLE_DOORS_LOCKED: u64 = 0xF8A2_AA26_6908_7595;
const H_GET_DOOR_ANGLE: u64 = 0x098A_5D55_219F_EBD4;
const H_SET_DOOR_OPEN: u64 = 0x5B98_DBED_AAF3_1C6D;
const H_SET_DOOR_SHUT: u64 = 0xE02F_15F6_95C3_DB46;
const H_GET_SLOT_ITEM: u64 = 0x5F92_5840_40AF_FA8B;
const H_FIT_ITEM: u64 = 0xF8D9_720A_B963_3C40;
const H_REMOVE_ITEM: u64 = 0xBAF4_5734_DD93_7C4E;
const H_MOD_ITEM_SLOT: u64 = 0xAC7E_989C_A030_3B7A;
const H_PAINT_RGB: u64 = 0xCC96_74C5_3671_0C5C;
const H_OVERRIDE_NITROUS_CAP: u64 = 0x2004_0CD6_E831_8D64;
const H_SET_NITROUS_LEVEL: u64 = 0xF860_8BD9_6BB7_A1E7;

const SLOT_PRIMARY: u32 = 0xFDB5_08CB;
const SLOT_SECONDARY: u32 = 0x9685_3611;
const SLOT_SECONDARY_ALT: u32 = 0x32A8_7BF6;
const ITEM_NITROUS_BASIC: u32 = 0x587B_20F4;
const MOD_ITEM_CATALOG_RVA: usize = 0x0AB8_3EB8;
const ITEM_DATABASE_BASE_RVA: usize = 0x0AB8_3EC0;
const TITLE_TIMESTAMP_1_0_2_1: u32 = 0x6AF7_83D4;

struct ArchiveEntry {
    name_lower: Box<[u8]>,
    chunk_start: usize,
    chunk_end: usize,
}

struct Chunk {
    archive_id: u32,
    offset: u64,
    decompressed_size: u64,
    bytes: Box<[u8]>,
}

struct Pack {
    archives: Box<[ArchiveEntry]>,
    chunks: Box<[Chunk]>,
}

struct RawRow {
    arch: Vec<u8>,
    off: u64,
    sz: u64,
    ord: usize,
    bytes: Box<[u8]>,
}

fn decode_zrun(enc: &[u8], expected_len: usize) -> Result<Box<[u8]>, String> {
    let mut out = vec![0u8; expected_len];
    let mut pos = 0usize;
    let mut i = 0usize;
    while i < enc.len() {
        let b = enc[i];
        i += 1;
        if b != 0 {
            if pos >= expected_len {
                return Err("uno.pack: zrun overflow".into());
            }
            out[pos] = b;
            pos += 1;
        } else {
            let tag = *enc
                .get(i)
                .ok_or_else(|| "uno.pack: truncated zrun tag".to_owned())?;
            i += 1;
            let run = if tag < 255 {
                usize::from(tag)
            } else {
                let raw = enc
                    .get(i..i + 4)
                    .ok_or_else(|| "uno.pack: truncated zrun len".to_owned())?;
                i += 4;
                u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as usize
            };
            pos = pos
                .checked_add(run)
                .ok_or_else(|| "uno.pack: zrun pos overflow".to_owned())?;
            if pos > expected_len {
                return Err("uno.pack: zrun exceeds chunk size".into());
            }
        }
    }
    if pos != expected_len {
        return Err(format!(
            "uno.pack: decoded size mismatch ({pos} != {expected_len})"
        ));
    }
    Ok(out.into_boxed_slice())
}

impl Pack {
    fn load(pack_dir: &Path) -> Result<Self, String> {
        let bundle_path = pack_dir.join("uno.pack");
        if bundle_path.is_file() {
            return Self::load_bundle(&bundle_path);
        }
        Self::load_manifest(pack_dir)
    }

    fn load_bundle(bundle_path: &Path) -> Result<Self, String> {
        let blob = fs::read(bundle_path)
            .map_err(|e| format!("could not read {}: {e}", bundle_path.display()))?;
        if blob.len() < 12 || &blob[..8] != b"UNOPACK1" {
            return Err(format!("invalid magic in {}", bundle_path.display()));
        }
        let count = u32::from_le_bytes([blob[8], blob[9], blob[10], blob[11]]) as usize;
        let mut cur = 12usize;
        let mut rows = Vec::with_capacity(count.min(4096));
        for ord in 0..count {
            let hdr = blob
                .get(cur..cur + 27)
                .ok_or_else(|| format!("uno.pack truncated at entry {ord}"))?;
            cur += 27;
            let arch_len = u16::from_le_bytes([hdr[0], hdr[1]]) as usize;
            let off = u64::from_le_bytes(hdr[2..10].try_into().unwrap());
            let sz = u64::from_le_bytes(hdr[10..18].try_into().unwrap());
            let kind = hdr[18];
            let payload_len = usize::try_from(u64::from_le_bytes(hdr[19..27].try_into().unwrap()))
                .map_err(|_| "uno.pack: payload_len overflow".to_owned())?;
            let expected =
                usize::try_from(sz).map_err(|_| "uno.pack: chunk size overflow".to_owned())?;
            let arch_raw = blob
                .get(cur..cur + arch_len)
                .ok_or_else(|| "uno.pack: truncated archive name".to_owned())?;
            cur += arch_len;
            if arch_raw.is_empty() {
                return Err(format!("uno.pack entry {ord}: empty archive name"));
            }
            let payload = blob
                .get(cur..cur + payload_len)
                .ok_or_else(|| format!("uno.pack entry {ord}: truncated payload"))?;
            cur += payload_len;
            let bytes = match kind {
                0 => {
                    if payload.len() != expected {
                        return Err(format!("uno.pack entry {ord}: raw size mismatch"));
                    }
                    payload.to_vec().into_boxed_slice()
                }
                1 => decode_zrun(payload, expected)?,
                _ => return Err(format!("uno.pack entry {ord}: unknown encoding {kind}")),
            };
            rows.push(RawRow {
                arch: arch_raw.iter().map(u8::to_ascii_lowercase).collect(),
                off,
                sz,
                ord,
                bytes,
            });
        }
        Ok(Self::from_rows(rows))
    }

    fn load_manifest(pack_dir: &Path) -> Result<Self, String> {
        let manifest_path = pack_dir.join("patches.txt");
        let raw = fs::read_to_string(&manifest_path)
            .map_err(|e| format!("could not read {}: {e}", manifest_path.display()))?;
        let mut rows = Vec::new();
        for (idx, raw_line) in raw.lines().enumerate() {
            let line = raw_line.trim_end_matches('\r');
            let t = line.trim();
            if t.is_empty() || t.starts_with('#') {
                continue;
            }
            let cols: Vec<&str> = line.split('\t').collect();
            if cols.len() != 4 {
                return Err(format!(
                    "patches.txt line {}: expected 4 tab columns",
                    idx + 1
                ));
            }
            let arch_name = cols[0].trim().rsplit(['/', '\\']).next().unwrap_or("");
            if arch_name.is_empty() {
                return Err(format!("patches.txt line {}: invalid archive", idx + 1));
            }
            let off =
                parse_u64(cols[1]).ok_or_else(|| format!("bad offset at line {}", idx + 1))?;
            let sz = parse_u64(cols[2]).ok_or_else(|| format!("bad size at line {}", idx + 1))?;
            let rel = sanitize_rel(cols[3].trim())
                .ok_or_else(|| format!("unsafe path at line {}", idx + 1))?;
            let bytes = fs::read(pack_dir.join(&rel))
                .map_err(|e| format!("line {} read {}: {e}", idx + 1, rel.display()))?;
            if bytes.len() as u64 != sz {
                return Err(format!(
                    "line {} size mismatch: {} != {}",
                    idx + 1,
                    bytes.len(),
                    sz
                ));
            }
            rows.push(RawRow {
                arch: arch_name.bytes().map(|b| b.to_ascii_lowercase()).collect(),
                off,
                sz,
                ord: idx,
                bytes: bytes.into_boxed_slice(),
            });
        }
        Ok(Self::from_rows(rows))
    }

    fn from_rows(mut rows: Vec<RawRow>) -> Self {
        let mut names: Vec<Vec<u8>> = rows.iter().map(|r| r.arch.clone()).collect();
        names.sort();
        names.dedup();
        rows.sort_by(|a, b| {
            a.arch
                .cmp(&b.arch)
                .then(a.off.cmp(&b.off))
                .then(a.sz.cmp(&b.sz))
                .then(a.ord.cmp(&b.ord))
        });
        let mut chunks: Vec<Chunk> = Vec::with_capacity(rows.len());
        for r in rows {
            let aid = names.binary_search(&r.arch).unwrap() as u32;
            let c = Chunk {
                archive_id: aid,
                offset: r.off,
                decompressed_size: r.sz,
                bytes: r.bytes,
            };
            if let Some(p) = chunks.last_mut()
                && p.archive_id == c.archive_id
                && p.offset == c.offset
                && p.decompressed_size == c.decompressed_size
            {
                *p = c;
            } else {
                chunks.push(c);
            }
        }
        let mut archives = Vec::with_capacity(names.len());
        let mut cur = 0;
        for (i, n) in names.into_iter().enumerate() {
            let start = cur;
            while cur < chunks.len() && chunks[cur].archive_id == i as u32 {
                cur += 1;
            }
            archives.push(ArchiveEntry {
                name_lower: n.into_boxed_slice(),
                chunk_start: start,
                chunk_end: cur,
            });
        }
        Self {
            archives: archives.into_boxed_slice(),
            chunks: chunks.into_boxed_slice(),
        }
    }
}

fn parse_u64(s: &str) -> Option<u64> {
    let t = s.trim();
    if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(h, 16).ok()
    } else {
        t.parse::<u64>().ok()
    }
}

fn sanitize_rel(s: &str) -> Option<PathBuf> {
    if s.is_empty() || s.starts_with(['/', '\\']) || s.contains(':') {
        return None;
    }
    let mut out = PathBuf::new();
    for seg in s.split(['/', '\\']) {
        match seg {
            "" | ".." => return None,
            "." => continue,
            x => out.push(x),
        }
    }
    (!out.as_os_str().is_empty()).then_some(out)
}

unsafe extern "C" fn on_open(user: usize, path: *const u8, path_len: usize, _file_len: u64) -> u64 {
    if user == 0 || path.is_null() || path_len == 0 {
        return 0;
    }
    let raw = unsafe { std::slice::from_raw_parts(path, path_len) };
    let fname = match raw.iter().rposition(|&b| b == b'/' || b == b'\\') {
        Some(i) => &raw[i + 1..],
        None => raw,
    };
    if fname.is_empty() {
        return 0;
    }
    let pack = unsafe { &*(user as *const Pack) };
    match pack.archives.binary_search_by(|a| {
        a.name_lower
            .iter()
            .copied()
            .cmp(fname.iter().map(u8::to_ascii_lowercase))
    }) {
        Ok(i) => (i + 1) as u64,
        Err(_) => 0,
    }
}

unsafe extern "C" fn before_read(user: usize, token: u64, read: *const ReadInfo) -> ReadPlan {
    const MIN_SZ: usize = offset_of!(ReadInfo, destination_size) + size_of::<u64>();
    if user == 0 || token == 0 || read.is_null() {
        return ReadPlan::as_usual(0);
    }
    let sz = unsafe { read.cast::<u32>().read_unaligned() } as usize;
    if sz < MIN_SZ {
        return ReadPlan::as_usual(0);
    }
    let kind = unsafe { (&raw const (*read).path_kind).read_unaligned() };
    if kind != PATH_DSTORAGE {
        return ReadPlan::as_usual(0);
    }
    let off = unsafe { (&raw const (*read).offset).read_unaligned() };
    let dst_sz = unsafe { (&raw const (*read).destination_size).read_unaligned() };
    let pack = unsafe { &*(user as *const Pack) };
    let Some(arch) = pack.archives.get((token - 1) as usize) else {
        return ReadPlan::as_usual(0);
    };
    let slice = &pack.chunks[arch.chunk_start..arch.chunk_end];
    match slice.binary_search_by(|c| (c.offset, c.decompressed_size).cmp(&(off, dst_sz))) {
        Ok(li) => ReadPlan {
            kind: PLAN_SKIP,
            len: 0,
            cookie: (arch.chunk_start + li + 1) as u64,
        },
        Err(_) => ReadPlan::as_usual(0),
    }
}

unsafe extern "C" fn after_read(
    user: usize,
    _token: u64,
    _read: *const ReadInfo,
    out: *mut u8,
    out_len: usize,
    filled: usize,
    cookie: u64,
) -> i64 {
    if cookie == 0 {
        return i64::try_from(filled).unwrap_or(-1);
    }
    if user == 0 || out.is_null() {
        return -1;
    }
    let pack = unsafe { &*(user as *const Pack) };
    let Some(c) = pack.chunks.get((cookie - 1) as usize) else {
        return -1;
    };
    if out_len != c.bytes.len() {
        return -1;
    }
    if out_len > 0 {
        unsafe { std::ptr::copy_nonoverlapping(c.bytes.as_ptr(), out, out_len) };
    }
    out_len as i64
}

/// The Branco Banchisa catalogue items found on the title: primary item, then the secondary pair.
type FleetWhiteItems = (Option<u32>, Option<(u32, u32)>);

#[derive(Default)]
struct RuntimeState {
    last_spawn_at: Option<[f32; 3]>,
    spawn_exclude_veh: [u64; 2],
    paint_after_spawn_timer: f64,
    last_uno: [u64; 2],
    white_cached: Option<FleetWhiteItems>,
    boost_on: bool,
    boost_timer: f64,
}

struct UnoMod {
    host: Host,
    pack: &'static Pack,
    want_spawn: AtomicBool,
    want_panels: AtomicBool,
    want_boost: AtomicBool,
    fleet_white: AtomicBool,
    rt: Mutex<RuntimeState>,
}

impl NativeMod for UnoMod {
    fn init(host: Host) -> Result<Self, String> {
        let mod_dir = Path::new(host.mod_dir());
        let data_dir = Path::new(host.data_dir());
        let has_pack = |d: &Path| d.join("uno.pack").is_file() || d.join("patches.txt").is_file();
        let pack_dir = if has_pack(mod_dir) {
            mod_dir
        } else if has_pack(data_dir) {
            data_dir
        } else {
            return Err(format!(
                "uno.pack or patches.txt not found in {} or {}",
                mod_dir.display(),
                data_dir.display()
            ));
        };
        let pack = Pack::load(pack_dir)?;
        let count = pack.chunks.len();
        let leaked: &'static Pack = Box::leak(Box::new(pack));
        let watcher = FileWatcher {
            size: size_of::<FileWatcher>() as u32,
            on_open: Some(on_open),
            on_close: None,
            before_read: Some(before_read),
            after_read: Some(after_read),
        };
        if host
            .world()
            .watch_files(&watcher, std::ptr::from_ref(leaked) as usize)
            .is_none()
        {
            return Err("host refused FileWatcher registration".into());
        }
        host.log(
            LogLevel::Info,
            &format!(
                "uno-com-escada loaded {count} chunks from {}",
                pack_dir.display()
            ),
        );
        Ok(Self {
            host,
            pack: leaked,
            want_spawn: AtomicBool::new(false),
            want_panels: AtomicBool::new(false),
            want_boost: AtomicBool::new(false),
            fleet_white: AtomicBool::new(true),
            rt: Mutex::new(RuntimeState::default()),
        })
    }

    fn register(&self, host: Host) -> Result<(), String> {
        let _ = self.pack.chunks.len();
        let user = std::ptr::from_ref(self) as usize;
        let act = host.actions();
        act.action("deliver", "Deliver Uno com Escada")
            .description("Delivers an unlocked Branco Banchisa Uno com Escada ahead.")
            .default_key(KeyChord::new(VK_F8, 0))
            .on_trigger(on_deliver_act, user);
        act.action("panels", "Toggle Doors, Hood & Tailgate")
            .description("Opens or closes both doors, the hood, and the hatchback tailgate.")
            .default_key(KeyChord::new(VK_F8, MOD_SHIFT))
            .on_trigger(on_panels_act, user);
        act.action("boost", "Toggle Ladder Boost")
            .description("Enables or disables Firma ladder nitrous boost.")
            .default_key(KeyChord::new(VK_F8, MOD_CTRL))
            .on_trigger(on_boost_act, user);

        let cfg = host.config();
        if let Some(id) = cfg.register_bool(
            "fleet_white",
            "Fleet White paint",
            "Paints delivered vehicles Branco Banchisa Fleet White.",
            true,
            Some(on_white_cfg),
            user,
        ) {
            self.fleet_white.store(cfg.get_bool(id), Ordering::Release);
        }
        cfg.register_button(
            "btn_deliver",
            "Deliver Uno com Escada",
            "Delivers an Uno com Escada ahead.",
            on_deliver_btn,
            user,
        );
        cfg.register_button(
            "btn_panels",
            "Toggle Doors, Hood & Tailgate",
            "Opens or closes all moving panels.",
            on_panels_btn,
            user,
        );
        cfg.register_button(
            "btn_boost",
            "Toggle Ladder Boost",
            "Toggles Firma ladder nitrous boost.",
            on_boost_btn,
            user,
        );
        let _ = host
            .events()
            .subscribe("pengvin:spawn_vehicle_result", on_spawn_result, user);
        Ok(())
    }

    fn tick(&self, _frame: u32, dt: f64, player_ready: bool) {
        if !player_ready {
            return;
        }
        if self.want_spawn.swap(false, Ordering::AcqRel) {
            self.do_spawn();
        }
        if self.want_panels.swap(false, Ordering::AcqRel) {
            self.do_toggle_panels();
        }
        if self.want_boost.swap(false, Ordering::AcqRel) {
            self.do_toggle_boost();
        }
        self.tick_post_spawn_and_boost(dt);
    }
}

impl UnoMod {
    fn player_ped(&self) -> [u64; 2] {
        unsafe { self.host.natives().call::<2>(H_PLAYER_PED_ID, &[]) }.unwrap_or([0, 0])
    }

    fn entity_exists(&self, e: [u64; 2]) -> bool {
        e != [0, 0]
            && (!self.host.natives().exists(H_DOES_ENTITY_EXIST)
                || unsafe { self.host.natives().call::<1>(H_DOES_ENTITY_EXIST, &e) }
                    .is_some_and(|r| (r[0] & 0xFF) != 0))
    }

    fn is_uno_host(&self, e: [u64; 2]) -> bool {
        e != [0, 0]
            && unsafe { self.host.natives().call::<1>(H_GET_ENTITY_MODEL, &e) }.is_some_and(|r| {
                r[0] == MODEL_UNO_BLISTA2
                    || (r[0] as u32) == (MODEL_UNO_BLISTA2 as u32)
                    || (r[0] as u32) == JOAAT_BLISTA2
            })
    }

    fn closest_vehicle_at(&self, at: [f32; 3], radius: f32, model: u32) -> Option<[u64; 2]> {
        let v = unsafe {
            self.host.natives().call::<2>(
                H_GET_CLOSEST_VEHICLE,
                &[
                    u64::from(at[0].to_bits()) | (u64::from(at[1].to_bits()) << 32),
                    u64::from(at[2].to_bits()),
                    u64::from(radius.to_bits()),
                    u64::from(model),
                    70,
                ],
            )
        }?;
        (v != [0, 0]).then_some(v)
    }

    fn resolve_spawned_uno(&self, st: &mut RuntimeState) -> Option<[u64; 2]> {
        let at = st.last_spawn_at?;
        let candidate = self
            .closest_vehicle_at(at, 6.0, JOAAT_BLISTA2)
            .or_else(|| self.closest_vehicle_at(at, 6.0, MODEL_UNO_BLISTA2 as u32))
            .or_else(|| self.closest_vehicle_at(at, 3.0, 0));
        if let Some(v) = candidate
            && v != st.spawn_exclude_veh
        {
            st.last_uno = v;
            st.last_spawn_at = None;
            return Some(v);
        }
        None
    }

    fn target_vehicle(&self, st: &mut RuntimeState) -> Option<[u64; 2]> {
        let ped = self.player_ped();
        let used = if ped != [0, 0] {
            unsafe {
                self.host
                    .natives()
                    .call::<2>(H_GET_VEHICLE_PED_IS_USING, &[ped[0], ped[1], 0])
            }
            .filter(|&v| v != [0, 0])
        } else {
            None
        };
        if let Some(v) = used
            && self.is_uno_host(v)
        {
            st.last_uno = v;
            return Some(v);
        }
        if let Some(v) = self.resolve_spawned_uno(st) {
            return Some(v);
        }
        if self.entity_exists(st.last_uno) {
            return Some(st.last_uno);
        }
        if let Some(v) = used {
            st.last_uno = v;
            return Some(v);
        }
        if ped != [0, 0]
            && let Some(c) = unsafe {
                self.host
                    .natives()
                    .call::<2>(H_GET_ENTITY_COORDS, &[ped[0], ped[1], 0])
            }
        {
            let at = [
                f32::from_bits(c[0] as u32),
                f32::from_bits((c[0] >> 32) as u32),
                f32::from_bits(c[1] as u32),
            ];
            if let Some(v) = self.closest_vehicle_at(at, 10.0, JOAAT_BLISTA2) {
                st.last_uno = v;
                return Some(v);
            }
        }
        None
    }

    fn ped_heading_rad(&self, ped: [u64; 2]) -> f32 {
        unsafe { self.host.natives().call::<1>(H_GET_ENTITY_HEADING, &ped) }
            .map(|r| f32::from_bits(r[0] as u32))
            .unwrap_or(0.0)
    }

    fn do_spawn(&self) {
        self.do_spawn_pose(4.6, 0.0, 0.0);
    }

    fn do_spawn_pose(&self, dist: f32, rel_deg: f32, lat: f32) {
        let ped = self.player_ped();
        if ped == [0, 0] {
            return;
        }
        let cur_veh = unsafe {
            self.host
                .natives()
                .call::<2>(H_GET_VEHICLE_PED_IS_USING, &[ped[0], ped[1], 0])
        }
        .unwrap_or([0, 0]);
        let Some(c) = (unsafe {
            self.host
                .natives()
                .call::<2>(H_GET_ENTITY_COORDS, &[ped[0], ped[1], 1])
        }) else {
            return;
        };
        let x = f32::from_bits(c[0] as u32);
        let y = f32::from_bits((c[0] >> 32) as u32);
        let z = f32::from_bits(c[1] as u32);
        // Prefer gameplay cam yaw (degrees -> radians) if available, otherwise ped heading (already radians!):
        let view_rad = if self.host.natives().exists(H_GET_GAMEPLAY_CAM_ROT)
            && let Some(r) = unsafe { self.host.natives().call::<2>(H_GET_GAMEPLAY_CAM_ROT, &[2]) }
        {
            let yaw = f32::from_bits(r[1] as u32);
            if yaw.is_finite() {
                yaw.to_radians()
            } else {
                self.ped_heading_rad(ped)
            }
        } else {
            self.ped_heading_rad(ped)
        };
        if ![x, y, z, view_rad, dist, rel_deg, lat]
            .iter()
            .all(|v| v.is_finite())
        {
            return;
        }
        let (sin, cos) = view_rad.sin_cos();
        // Forward is (-sin, +cos), Right is (+cos, +sin):
        let at = [x - sin * dist + cos * lat, y + cos * dist + sin * lat, z];
        let car_heading_rad = (view_rad + rel_deg.to_radians()).rem_euclid(std::f32::consts::TAU);
        let payload = format!(
            "{MODEL_UNO_BLISTA2:#x} {} {} {} {}",
            at[0], at[1], at[2], car_heading_rad
        );
        if self
            .host
            .events()
            .emit("pengvin:spawn_vehicle", &payload, 0)
        {
            let mut st = self.rt.lock().unwrap_or_else(|e| e.into_inner());
            st.last_spawn_at = Some(at);
            st.spawn_exclude_veh = cur_veh;
            st.paint_after_spawn_timer = 0.0;
        } else {
            self.host.toast("Vehicle delivery unavailable.", 3000);
        }
    }

    fn do_toggle_panels(&self) {
        let mut st = self.rt.lock().unwrap_or_else(|e| e.into_inner());
        let Some(v) = self.target_vehicle(&mut st) else {
            self.host.toast("No Uno nearby.", 2500);
            return;
        };
        let n = self.host.natives();
        let any_open = [0i32, 1, 4, 5].into_iter().any(|d| {
            unsafe { n.call::<1>(H_GET_DOOR_ANGLE, &[v[0], v[1], d as u32 as u64]) }
                .map(|r| f32::from_bits(r[0] as u32) > 0.1)
                .unwrap_or(false)
        });
        for d in [0i32, 1, 4, 5] {
            if any_open {
                unsafe { n.call_void(H_SET_DOOR_SHUT, &[v[0], v[1], d as u32 as u64, 0]) };
            } else {
                unsafe { n.call_void(H_SET_DOOR_OPEN, &[v[0], v[1], d as u32 as u64, 0, 0]) };
            }
        }
        self.host.toast(
            if any_open {
                "Doors, hood, and tailgate closed."
            } else {
                "Doors, hood, and tailgate opened."
            },
            2500,
        );
    }

    fn do_toggle_boost(&self) {
        let mut st = self.rt.lock().unwrap_or_else(|e| e.into_inner());
        let Some(v) = self.target_vehicle(&mut st) else {
            self.host.toast("No Uno nearby.", 2500);
            return;
        };
        st.boost_on = !st.boost_on;
        let n = self.host.natives();
        if st.boost_on {
            unsafe {
                n.call_void(H_FIT_ITEM, &[v[0], v[1], u64::from(ITEM_NITROUS_BASIC), 0]);
                n.call_void(
                    H_OVERRIDE_NITROUS_CAP,
                    &[v[0], v[1], u64::from(1.0f32.to_bits())],
                );
                n.call_void(
                    H_SET_NITROUS_LEVEL,
                    &[v[0], v[1], u64::from(1.0f32.to_bits())],
                );
            }
            self.host.toast("Ladder boost enabled.", 2500);
        } else {
            unsafe {
                n.call_void(H_OVERRIDE_NITROUS_CAP, &[v[0], v[1], 0]);
                n.call_void(H_REMOVE_ITEM, &[v[0], v[1], u64::from(ITEM_NITROUS_BASIC)]);
            }
            self.host.toast("Ladder boost disabled.", 2500);
        }
    }

    fn tick_post_spawn_and_boost(&self, dt: f64) {
        let mut st = self.rt.lock().unwrap_or_else(|e| e.into_inner());
        if st.paint_after_spawn_timer > 0.0 {
            st.paint_after_spawn_timer -= dt;
            if st.paint_after_spawn_timer <= 0.0 {
                let resolved = self
                    .resolve_spawned_uno(&mut st)
                    .or_else(|| self.target_vehicle(&mut st));
                if let Some(v) = resolved {
                    st.paint_after_spawn_timer = 0.0;
                    unsafe {
                        self.host
                            .natives()
                            .call_void(H_SET_VEHICLE_DOORS_LOCKED, &[v[0], v[1], 1])
                    };
                    if self.fleet_white.load(Ordering::Acquire) {
                        self.apply_branco_banchisa(v, &mut st);
                    }
                } else {
                    st.paint_after_spawn_timer = 0.0;
                }
            }
        }
        if st.boost_on {
            st.boost_timer += dt;
            if st.boost_timer >= 0.25 {
                st.boost_timer = 0.0;
                if let Some(v) = self.target_vehicle(&mut st) {
                    unsafe {
                        self.host.natives().call_void(
                            H_SET_NITROUS_LEVEL,
                            &[v[0], v[1], u64::from(1.0f32.to_bits())],
                        );
                    }
                }
            }
        }
    }

    fn apply_branco_banchisa(&self, v: [u64; 2], st: &mut RuntimeState) {
        if self.host.title_timestamp() != TITLE_TIMESTAMP_1_0_2_1 {
            return;
        }
        let paints = match st.white_cached {
            Some(c) => c,
            None => {
                let c = self.scan_white_paints();
                st.white_cached = Some(c);
                c
            }
        };
        let n = self.host.natives();
        if let Some(pri) = paints.0 {
            if let Some(cur) =
                unsafe { n.call::<1>(H_GET_SLOT_ITEM, &[v[0], v[1], u64::from(SLOT_PRIMARY)]) }
            {
                let c = cur[0] as u32;
                if c != 0 && c != SLOT_PRIMARY && c != pri {
                    unsafe { n.call_void(H_REMOVE_ITEM, &[v[0], v[1], u64::from(c)]) };
                }
            }
            unsafe { n.call_void(H_FIT_ITEM, &[v[0], v[1], u64::from(pri), 0]) };
        }
        if let Some((slot, sec)) = paints.1 {
            if let Some(cur) =
                unsafe { n.call::<1>(H_GET_SLOT_ITEM, &[v[0], v[1], u64::from(slot)]) }
            {
                let c = cur[0] as u32;
                if c != 0 && c != slot && c != sec {
                    unsafe { n.call_void(H_REMOVE_ITEM, &[v[0], v[1], u64::from(c)]) };
                }
            }
            unsafe { n.call_void(H_FIT_ITEM, &[v[0], v[1], u64::from(sec), 0]) };
        }
    }

    fn scan_white_paints(&self) -> (Option<u32>, Option<(u32, u32)>) {
        let mem = self.host.memory();
        let base = self.host.title_base();
        let read_u64 = |a: usize| -> Option<u64> {
            let mut b = [0u8; 8];
            mem.read(a, &mut b).then(|| u64::from_le_bytes(b))
        };
        let read_u32 = |a: usize| -> Option<u32> {
            let mut b = [0u8; 4];
            mem.read(a, &mut b).then(|| u32::from_le_bytes(b))
        };
        let (Some(cat), Some(db)) = (
            read_u64(base + MOD_ITEM_CATALOG_RVA),
            read_u64(base + ITEM_DATABASE_BASE_RVA),
        ) else {
            return (None, None);
        };
        if cat < 0x10000 || db < 0x10000 {
            return (None, None);
        }
        let count = read_u32(cat as usize + 0x14).unwrap_or(0);
        let offs_at = read_u64(cat as usize + 0x18).unwrap_or(0);
        if count == 0 || count > 262_144 || offs_at < 0x10000 {
            return (None, None);
        }
        let mut raw_offs = vec![0u8; (count as usize) * 4];
        if !mem.read(offs_at as usize, &mut raw_offs) {
            return (None, None);
        }
        let n = self.host.natives();
        let mut best_p: Option<(i64, u32)> = None;
        let mut best_s: Option<(i64, u32)> = None;
        let mut best_sa: Option<(i64, u32)> = None;
        for chunk in raw_offs.as_chunks::<4>().0 {
            let off = u32::from_le_bytes(*chunk);
            if off == 0 {
                continue;
            }
            let mut hdr = [0u8; 0x24];
            if !mem.read(db as usize + off as usize, &mut hdr) || hdr[0x19] != 1 {
                continue;
            }
            let hash = u32::from_le_bytes([hdr[0x20], hdr[0x21], hdr[0x22], hdr[0x23]]);
            if hash == 0 {
                continue;
            }
            let meta = u64::from_le_bytes(hdr[0x10..0x18].try_into().unwrap());
            if meta >= 0x10000 {
                let s = read_u32(meta as usize + 0x0C).unwrap_or(0);
                if s != SLOT_PRIMARY
                    && s != SLOT_SECONDARY
                    && s != SLOT_SECONDARY_ALT
                    && s != 0x5A3D_8325
                {
                    continue;
                }
            } else {
                continue;
            }
            #[repr(align(16))]
            struct Rgb([i32; 4]);
            let mut rgb = Rgb([0; 4]);
            let ok = unsafe {
                n.call::<1>(
                    H_PAINT_RGB,
                    &[
                        u64::from(hash),
                        (&raw mut rgb.0[0]) as usize as u64,
                        (&raw mut rgb.0[1]) as usize as u64,
                        (&raw mut rgb.0[2]) as usize as u64,
                    ],
                )
            }
            .is_some_and(|r| (r[0] & 0xFF) != 0);
            if !ok {
                continue;
            }
            let slot = unsafe { n.call::<1>(H_MOD_ITEM_SLOT, &[u64::from(hash)]) }
                .map(|r| r[0] as u32)
                .unwrap_or(0);
            let dr = i64::from(rgb.0[0].clamp(0, 255)) - 242;
            let dg = i64::from(rgb.0[1].clamp(0, 255)) - 244;
            let db_c = i64::from(rgb.0[2].clamp(0, 255)) - 245;
            let dist = dr * dr + dg * dg + db_c * db_c;
            let upd = |slot_best: &mut Option<(i64, u32)>| {
                if slot_best.is_none_or(|(d, _)| dist < d) {
                    *slot_best = Some((dist, hash));
                }
            };
            match slot {
                SLOT_PRIMARY => upd(&mut best_p),
                SLOT_SECONDARY => upd(&mut best_s),
                SLOT_SECONDARY_ALT => upd(&mut best_sa),
                _ => {}
            }
        }
        let sec = best_s
            .map(|(_, h)| (SLOT_SECONDARY, h))
            .or_else(|| best_sa.map(|(_, h)| (SLOT_SECONDARY_ALT, h)));
        (best_p.map(|(_, h)| h), sec)
    }
}

unsafe extern "C" fn on_deliver_act(user: usize, _: ActionId) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if user != 0 {
            unsafe { &*(user as *const UnoMod) }
                .want_spawn
                .store(true, Ordering::Release);
        }
    }));
}
unsafe extern "C" fn on_panels_act(user: usize, _: ActionId) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if user != 0 {
            unsafe { &*(user as *const UnoMod) }
                .want_panels
                .store(true, Ordering::Release);
        }
    }));
}
unsafe extern "C" fn on_boost_act(user: usize, _: ActionId) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if user != 0 {
            unsafe { &*(user as *const UnoMod) }
                .want_boost
                .store(true, Ordering::Release);
        }
    }));
}
unsafe extern "C" fn on_deliver_btn(user: usize, _: ConfigId) {
    unsafe { on_deliver_act(user, 0) };
}
unsafe extern "C" fn on_panels_btn(user: usize, _: ConfigId) {
    unsafe { on_panels_act(user, 0) };
}
unsafe extern "C" fn on_boost_btn(user: usize, _: ConfigId) {
    unsafe { on_boost_act(user, 0) };
}
unsafe extern "C" fn on_white_cfg(user: usize, _: ConfigId, val: bool) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if user != 0 {
            unsafe { &*(user as *const UnoMod) }
                .fleet_white
                .store(val, Ordering::Release);
        }
    }));
}
unsafe extern "C" fn on_spawn_result(user: usize, _topic: Utf8, payload: Utf8) {
    let _ = catch_unwind(AssertUnwindSafe(|| {
        if user == 0 {
            return;
        }
        let m = unsafe { &*(user as *const UnoMod) };
        if let Some(txt) = unsafe { payload.text(256) }
            && txt.trim() == "ok"
        {
            m.host.toast("Uno com Escada delivered.", 3000);
            m.rt.lock()
                .unwrap_or_else(|e| e.into_inner())
                .paint_after_spawn_timer = 0.25;
        }
    }));
}

declare_mod!(UnoMod);

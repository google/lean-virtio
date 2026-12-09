// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Zero-dependency Rust FFI skeleton for `conformance/auditor/recorder/lv_trace_recorder.h`.
//! Needs Rust 1.82+ (`unsafe extern` blocks and C-string literals).
//!
//! Plain rustc (from the repository root):
//!   printf '#define LV_TRACE_RECORDER_IMPLEMENTATION\n#include "lv_trace_recorder.h"\n' > /tmp/lv_rec_shim.c
//!   cc -std=c99 -O2 -fPIC -I conformance/auditor/recorder -c /tmp/lv_rec_shim.c -o /tmp/lv_rec.o
//!   ar crs /tmp/liblv_rec.a /tmp/lv_rec.o
//!   rustc --edition 2021 -O conformance/auditor/recorder/examples/rust_ffi_skeleton.rs \
//!         -L native=/tmp -l static=lv_rec -o /tmp/rust_rec_skeleton
//!   /tmp/rust_rec_skeleton /tmp/rust_rec.jsonl
//!   python3 -B conformance/auditor/audit/lv_audit.py audit /tmp/rust_rec.jsonl
//!
//! Cargo `build.rs` (no `cc` crate; set `LV_REC_DIR` to `conformance/auditor/recorder`):
//!   use std::{env, fs, path::Path, process::Command};
//!   fn main() {
//!       let out = env::var("OUT_DIR").unwrap();
//!       let inc = env::var("LV_REC_DIR").unwrap();
//!       let shim = Path::new(&out).join("lv_rec_shim.c");
//!       fs::write(&shim, "#define LV_TRACE_RECORDER_IMPLEMENTATION\n#include \"lv_trace_recorder.h\"\n").unwrap();
//!       let obj = Path::new(&out).join("lv_rec.o");
//!       let lib = Path::new(&out).join("liblv_rec.a");
//!       let run = |c: &mut Command| assert!(c.status().unwrap().success());
//!       run(Command::new("cc").args(["-std=c99", "-O2", "-fPIC", "-I", &inc, "-c"])
//!           .args([shim.to_str().unwrap(), "-o", obj.to_str().unwrap()]));
//!       run(Command::new("ar").args(["crs", lib.to_str().unwrap(), obj.to_str().unwrap()]));
//!       println!("cargo:rustc-link-search=native={out}");
//!       println!("cargo:rustc-link-lib=static=lv_rec");
//!       println!("cargo:rerun-if-changed={inc}/lv_trace_recorder.h");
//!   }

#![allow(dead_code)]

use std::ffi::{c_char, c_int, c_uint, c_void};
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::mem::{offset_of, size_of};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::ptr;
use std::sync::{Arc, Mutex};

pub const LV_REC_OK: c_int = 0;
pub const LV_REC_E_ARGS: c_int = -1;
pub const LV_REC_E_QUEUES: c_int = -2;
pub const LV_REC_E_RAM: c_int = -3;
pub const LV_REC_E_NO_MEMORY: c_int = -4;

pub const LV_REC_PCI: c_int = 0;
pub const LV_REC_MMIO: c_int = 1;

pub const LV_REC_SPACE_COMMON: c_int = 0;
pub const LV_REC_SPACE_DEVICE: c_int = 1;
pub const LV_REC_SPACE_ISR: c_int = 2;
pub const LV_REC_SPACE_NOTIFY: c_int = 3;
pub const LV_REC_SPACE_MMIO: c_int = 4;

pub const LV_REC_F_NO_DIFF: c_uint = 0x1;
pub const LV_REC_F_NO_READABLE_DIFF: c_uint = 0x2;
pub const LV_REC_F_FLUSH_EACH: c_uint = 0x4;

#[repr(C)]
pub struct LvRec {
    _private: [u8; 0],
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct LvRecRange {
    pub base: u64,
    pub len: u64,
}

pub type LvRecReadGuestFn =
    unsafe extern "C" fn(ctx: *mut c_void, gpa: u64, buf: *mut u8, len: usize) -> c_int;
pub type LvRecWriteFn =
    unsafe extern "C" fn(ctx: *mut c_void, data: *const c_char, len: usize) -> c_int;

#[repr(C)]
pub struct LvRecConfig {
    pub transport: c_int,
    pub device_features: u64,
    pub device_features_hi: u64,
    pub ram: *const LvRecRange,
    pub n_ram: c_uint,
    pub queue_max_sizes: *const u16,
    pub n_queues: c_uint,
    pub read_guest: Option<LvRecReadGuestFn>,
    pub guest_ctx: *mut c_void,
    pub out: *mut c_void,
    pub write: Option<LvRecWriteFn>,
    pub write_ctx: *mut c_void,
    pub producer: *const c_char,
    pub flags: c_uint,
    pub pci_msix: c_int,
    pub pci_msix_vectors: c_uint,
    pub mmio_device_id: c_uint,
    pub scratch: *mut c_void,
    pub scratch_len: usize,
}

// Layout guards for LP64 targets (x86_64 / aarch64 Linux and macOS).
#[cfg(all(target_pointer_width = "64", unix))]
const _: () = {
    assert!(size_of::<LvRecRange>() == 16);
    assert!(offset_of!(LvRecRange, base) == 0);
    assert!(offset_of!(LvRecRange, len) == 8);

    assert!(size_of::<LvRecConfig>() == 136);
    assert!(offset_of!(LvRecConfig, transport) == 0);
    assert!(offset_of!(LvRecConfig, device_features) == 8);
    assert!(offset_of!(LvRecConfig, device_features_hi) == 16);
    assert!(offset_of!(LvRecConfig, ram) == 24);
    assert!(offset_of!(LvRecConfig, n_ram) == 32);
    assert!(offset_of!(LvRecConfig, queue_max_sizes) == 40);
    assert!(offset_of!(LvRecConfig, n_queues) == 48);
    assert!(offset_of!(LvRecConfig, read_guest) == 56);
    assert!(offset_of!(LvRecConfig, guest_ctx) == 64);
    assert!(offset_of!(LvRecConfig, out) == 72);
    assert!(offset_of!(LvRecConfig, write) == 80);
    assert!(offset_of!(LvRecConfig, write_ctx) == 88);
    assert!(offset_of!(LvRecConfig, producer) == 96);
    assert!(offset_of!(LvRecConfig, flags) == 104);
    assert!(offset_of!(LvRecConfig, pci_msix) == 108);
    assert!(offset_of!(LvRecConfig, pci_msix_vectors) == 112);
    assert!(offset_of!(LvRecConfig, mmio_device_id) == 116);
    assert!(offset_of!(LvRecConfig, scratch) == 120);
    assert!(offset_of!(LvRecConfig, scratch_len) == 128);
};

unsafe extern "C" {
    pub fn lv_rec_open(cfg: *const LvRecConfig) -> *mut LvRec;
    pub fn lv_rec_close(rec: *mut LvRec) -> c_int;
    pub fn lv_rec_strerror(code: c_int) -> *const c_char;
    pub fn lv_rec_reg_access(
        rec: *mut LvRec,
        is_write: c_int,
        offset: u32,
        width: c_uint,
        value: u64,
    );
    pub fn lv_rec_reg_access_ex(
        rec: *mut LvRec,
        space: c_int,
        is_write: c_int,
        offset: u32,
        width: c_uint,
        value: u64,
    );
    pub fn lv_rec_queue_begin(rec: *mut LvRec, qidx: c_uint);
    pub fn lv_rec_queue_end(rec: *mut LvRec, qidx: c_uint, irq_fired: c_int, needs_reset: c_int);
    pub fn lv_rec_queue_abort(rec: *mut LvRec, qidx: c_uint);
    pub fn lv_rec_note_write(rec: *mut LvRec, gpa: u64, len: u64);
    pub fn lv_rec_note_write_q(rec: *mut LvRec, qidx: c_uint, gpa: u64, len: u64);
    pub fn lv_rec_config_change(rec: *mut LvRec, offset: u32, data: *const c_void, len: usize);
    pub fn lv_rec_needs_reset(rec: *mut LvRec);
    pub fn lv_rec_used_irq(rec: *mut LvRec, qidx: c_uint);
    pub fn lv_rec_queue_reset_done(rec: *mut LvRec, qidx: c_uint);
    pub fn lv_rec_suspend_done(rec: *mut LvRec, ok: c_int);
    pub fn lv_rec_resume_done(rec: *mut LvRec, ok: c_int);
    pub fn lv_rec_set_driver_features(rec: *mut LvRec, features: u64);
    pub fn lv_rec_set_queue(
        rec: *mut LvRec,
        qidx: c_uint,
        size: u16,
        desc_gpa: u64,
        driver_gpa: u64,
        device_gpa: u64,
    );
    pub fn lv_rec_note(rec: *mut LvRec, text: *const c_char);
}

// ---- Thread-safe wrapper & callbacks (replace with your device's RAM and sink). ----

pub struct GuestRam {
    pub mem: Vec<u8>,
}

impl GuestRam {
    fn write_u16(&mut self, gpa: u64, v: u16) {
        self.mem[gpa as usize..gpa as usize + 2].copy_from_slice(&v.to_le_bytes());
    }
    fn write_u32(&mut self, gpa: u64, v: u32) {
        self.mem[gpa as usize..gpa as usize + 4].copy_from_slice(&v.to_le_bytes());
    }
    fn write_u64(&mut self, gpa: u64, v: u64) {
        self.mem[gpa as usize..gpa as usize + 8].copy_from_slice(&v.to_le_bytes());
    }
}

unsafe extern "C" fn read_guest_cb(
    ctx: *mut c_void,
    gpa: u64,
    buf: *mut u8,
    len: usize,
) -> c_int {
    let ok = catch_unwind(AssertUnwindSafe(|| {
        if ctx.is_null() || (len > 0 && buf.is_null()) {
            return false;
        }
        let ram_lock = unsafe { &*(ctx as *const Mutex<GuestRam>) };
        let Ok(ram) = ram_lock.lock() else {
            return false;
        };
        let Some(start) = usize::try_from(gpa).ok() else {
            return false;
        };
        let Some(end) = start.checked_add(len) else {
            return false;
        };
        let Some(slice) = ram.mem.get(start..end) else {
            return false;
        };
        if len > 0 {
            unsafe { ptr::copy_nonoverlapping(slice.as_ptr(), buf, len) };
        }
        true
    }));
    if matches!(ok, Ok(true)) { 0 } else { -1 }
}

unsafe extern "C" fn write_trace_cb(
    ctx: *mut c_void,
    data: *const c_char,
    len: usize,
) -> c_int {
    let ok = catch_unwind(AssertUnwindSafe(|| {
        if ctx.is_null() {
            return false;
        }
        if len == 0 {
            return true;
        }
        if data.is_null() {
            return false;
        }
        // Must match the exact fat-pointer type allocated in `RecorderHandle::open`.
        let writer = unsafe { &mut *(ctx as *mut Box<dyn Write + Send>) };
        let bytes = unsafe { std::slice::from_raw_parts(data as *const u8, len) };
        writer.write_all(bytes).is_ok()
    }));
    if matches!(ok, Ok(true)) { 0 } else { -1 }
}

/// Owns the C `lv_rec*` inside a `Mutex`; sound as `Send + Sync` because every
/// FFI call holds the mutex, `writer_ptr` is heap-allocated via `Box::into_raw`
/// (never invalidated by moving `RecorderHandle`), and `close()` / `Drop` closes
/// the recorder before freeing `writer_ptr` and dropping `_ram`.
///
/// Lock ordering: never hold `ram.lock()` while calling `queue_begin` or
/// `queue_end`, because the C recorder invokes `read_guest_cb`, which locks
/// `ram` and would deadlock.
pub struct RecorderHandle {
    raw: Mutex<*mut LvRec>,
    writer_ptr: *mut Box<dyn Write + Send>,
    _ram: Arc<Mutex<GuestRam>>,
}

// Safety: `raw` and the writer behind `writer_ptr` are accessed exclusively
// while holding `self.raw`'s `Mutex` (or via `&mut self` in `close`/`Drop`),
// the boxed writer itself is `Send`, and `_ram` is `Arc<Mutex<GuestRam>>`.
unsafe impl Send for RecorderHandle {}
unsafe impl Sync for RecorderHandle {}

impl RecorderHandle {
    pub fn open(
        ram: Arc<Mutex<GuestRam>>,
        queue_max: Vec<u16>,
        out: Box<dyn Write + Send>,
    ) -> Result<Self, &'static str> {
        let ram_len = ram.lock().unwrap().mem.len() as u64;
        let ram_ranges = [LvRecRange {
            base: 0,
            len: ram_len,
        }];
        let writer_ptr: *mut Box<dyn Write + Send> = Box::into_raw(Box::new(out));
        let cfg = LvRecConfig {
            transport: LV_REC_MMIO,
            device_features: 1u64 << 32, // VIRTIO_F_VERSION_1
            device_features_hi: 0,
            ram: ram_ranges.as_ptr(),
            n_ram: ram_ranges.len() as c_uint,
            queue_max_sizes: queue_max.as_ptr(),
            n_queues: queue_max.len() as c_uint,
            read_guest: Some(read_guest_cb),
            guest_ctx: Arc::as_ptr(&ram) as *mut c_void,
            out: ptr::null_mut(),
            write: Some(write_trace_cb),
            write_ctx: writer_ptr as *mut c_void,
            producer: c"rust-ffi-skeleton".as_ptr(),
            flags: 0,
            pci_msix: 0,
            pci_msix_vectors: 0,
            mmio_device_id: 4,
            scratch: ptr::null_mut(),
            scratch_len: 0,
        };
        let raw = unsafe { lv_rec_open(&cfg) };
        if raw.is_null() {
            unsafe { drop(Box::from_raw(writer_ptr)) };
            return Err("lv_rec_open returned NULL");
        }
        Ok(Self {
            raw: Mutex::new(raw),
            writer_ptr,
            _ram: ram,
        })
    }

    pub fn reg(&self, is_write: bool, off: u32, width: u32, val: u64) {
        let guard = self.raw.lock().unwrap();
        unsafe { lv_rec_reg_access(*guard, c_int::from(is_write), off, width, val) };
    }

    /// Do not hold `ram.lock()` when calling this (triggers `read_guest_cb`).
    pub fn queue_begin(&self, qidx: u32) {
        let guard = self.raw.lock().unwrap();
        unsafe { lv_rec_queue_begin(*guard, qidx) };
    }

    /// Do not hold `ram.lock()` when calling this (triggers `read_guest_cb`).
    pub fn queue_end(&self, qidx: u32, irq_fired: bool, needs_reset: bool) {
        let guard = self.raw.lock().unwrap();
        unsafe {
            lv_rec_queue_end(
                *guard,
                qidx,
                c_int::from(irq_fired),
                c_int::from(needs_reset),
            );
        }
    }

    fn close_inner(&mut self) -> io::Result<()> {
        let mut rec_err = false;
        let raw = self.raw.get_mut().unwrap_or_else(|e| e.into_inner());
        if !raw.is_null() {
            rec_err = unsafe { lv_rec_close(*raw) } != 0;
            *raw = ptr::null_mut();
        }
        let mut flush_res = Ok(());
        if !self.writer_ptr.is_null() {
            let mut writer = unsafe { Box::from_raw(self.writer_ptr) };
            self.writer_ptr = ptr::null_mut();
            flush_res = writer.flush();
            drop(writer);
        }
        flush_res?;
        if rec_err {
            return Err(io::Error::other("lv_rec_close reported a sink write error"));
        }
        Ok(())
    }

    /// Flush and close the recorder, surfacing any sink or flush I/O error.
    pub fn close(mut self) -> io::Result<()> {
        self.close_inner()
    }
}

impl Drop for RecorderHandle {
    fn drop(&mut self) {
        let _ = self.close_inner();
    }
}

fn main() -> io::Result<()> {
    let out: Box<dyn Write + Send> = match std::env::args().nth(1) {
        Some(path) => Box::new(BufWriter::new(File::create(path)?)),
        None => Box::new(BufWriter::new(io::stdout())),
    };

    const QSIZE: u16 = 8;
    const DESC_GPA: u64 = 0x1000;
    const DRIVER_GPA: u64 = 0x2000;
    const DEVICE_GPA: u64 = 0x3000;
    const BUF_GPA: u64 = 0x4000;

    let ram = Arc::new(Mutex::new(GuestRam {
        mem: vec![0u8; 0x8000],
    }));
    {
        // Populate one writable descriptor (slot 0, 8 bytes) before starting bringup.
        let mut g = ram.lock().unwrap();
        g.write_u64(DESC_GPA, BUF_GPA);
        g.write_u32(DESC_GPA + 8, 8);
        g.write_u16(DESC_GPA + 12, 0x2); // VIRTQ_DESC_F_WRITE
        g.write_u16(DRIVER_GPA + 4, 0); // avail.ring[0] = 0
        g.write_u16(DRIVER_GPA + 2, 1); // avail.idx = 1
    }

    let rec = RecorderHandle::open(Arc::clone(&ram), vec![QSIZE], out).map_err(io::Error::other)?;

    // Record a clean modern virtio-mmio bringup + one queue step.
    rec.reg(false, 0x000, 4, 0x7472_6976); // MagicValue ("virt")
    rec.reg(false, 0x004, 4, 2); // Version
    rec.reg(false, 0x008, 4, 4); // DeviceID
    rec.reg(true, 0x070, 4, 0); // Status = 0 (reset)
    rec.reg(true, 0x070, 4, 1); // ACKNOWLEDGE
    rec.reg(true, 0x070, 4, 3); // DRIVER
    rec.reg(true, 0x014, 4, 0); // DeviceFeaturesSel = 0
    rec.reg(false, 0x010, 4, 0);
    rec.reg(true, 0x014, 4, 1); // DeviceFeaturesSel = 1
    rec.reg(false, 0x010, 4, 1); // VIRTIO_F_VERSION_1 (bit 32)
    rec.reg(true, 0x024, 4, 0); // DriverFeaturesSel = 0
    rec.reg(true, 0x020, 4, 0);
    rec.reg(true, 0x024, 4, 1); // DriverFeaturesSel = 1
    rec.reg(true, 0x020, 4, 1);
    rec.reg(true, 0x070, 4, 11); // FEATURES_OK
    rec.reg(false, 0x070, 4, 11);
    rec.reg(true, 0x030, 4, 0); // QueueSel = 0
    rec.reg(false, 0x044, 4, 0); // QueueReady == 0
    rec.reg(false, 0x034, 4, u64::from(QSIZE)); // QueueNumMax
    rec.reg(true, 0x038, 4, u64::from(QSIZE)); // QueueNum
    rec.reg(true, 0x080, 4, DESC_GPA); // QueueDescLow
    rec.reg(true, 0x084, 4, 0);
    rec.reg(true, 0x090, 4, DRIVER_GPA); // QueueDriverLow
    rec.reg(true, 0x094, 4, 0);
    rec.reg(true, 0x0A0, 4, DEVICE_GPA); // QueueDeviceLow
    rec.reg(true, 0x0A4, 4, 0);
    rec.reg(true, 0x044, 4, 1); // QueueReady = 1
    rec.reg(true, 0x070, 4, 15); // DRIVER_OK

    rec.reg(true, 0x050, 4, 0); // QueueNotify(0)
    rec.queue_begin(0);
    {
        let mut g = ram.lock().unwrap();
        g.write_u32(BUF_GPA, 0x4433_2211);
        g.write_u32(DEVICE_GPA + 4, 0); // used.ring[0].id = 0
        g.write_u32(DEVICE_GPA + 8, 4); // used.ring[0].len = 4
        g.write_u16(DEVICE_GPA + 2, 1); // used.idx = 1
    }
    rec.queue_end(0, true, false);
    rec.reg(false, 0x060, 4, 1); // InterruptStatus
    rec.reg(true, 0x064, 4, 1); // InterruptACK
    rec.close()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    fn assert_send_sync<T: Send + Sync>() {}

    #[test]
    fn handle_is_send_and_sync() {
        assert_send_sync::<RecorderHandle>();
    }

    #[test]
    fn write_trace_cb_handles_zero_len_and_nulls() {
        let sink: Box<dyn Write + Send> = Box::new(Vec::<u8>::new());
        let ptr: *mut Box<dyn Write + Send> = Box::into_raw(Box::new(sink));
        unsafe {
            assert_eq!(write_trace_cb(ptr as *mut c_void, ptr::null(), 0), 0);
            assert_eq!(write_trace_cb(ptr as *mut c_void, ptr::null(), 4), -1);
            assert_eq!(write_trace_cb(ptr::null_mut(), ptr::null(), 0), -1);
            let msg = b"ok";
            assert_eq!(
                write_trace_cb(ptr as *mut c_void, msg.as_ptr() as *const c_char, msg.len()),
                0
            );
            drop(Box::from_raw(ptr));
        }
    }

    #[test]
    fn recorder_handle_close_and_poisoned_drop() {
        let ram = Arc::new(Mutex::new(GuestRam { mem: vec![0u8; 4096] }));
        let handle = RecorderHandle::open(Arc::clone(&ram), vec![8], Box::new(Vec::<u8>::new()))
            .expect("open");
        handle.close().expect("close");

        // Poison the internal mutex and verify Drop still closes without panicking or leaking.
        let poisoned = Arc::new(
            RecorderHandle::open(Arc::clone(&ram), vec![8], Box::new(Vec::<u8>::new()))
                .expect("open"),
        );
        let p2 = Arc::clone(&poisoned);
        let _ = thread::spawn(move || {
            let _g = p2.raw.lock().unwrap();
            panic!("intentional poison");
        })
        .join();
        assert!(poisoned.raw.is_poisoned());
        drop(poisoned);
    }
}

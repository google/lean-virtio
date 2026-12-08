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

//! Zero-dependency Rust FFI skeleton for the queue conformance C runner
//! (`conformance/queue/c/conformance_runner.h`, ABI v1). The callbacks below
//! forward to the built-in C reference; replace them with your device.
//! Needs Rust 1.82+ (`unsafe extern` blocks and C-string literals).
//!
//! Plain rustc (from the repository root):
//!   cc -std=c99 -O2 -fPIC -DVQ_CONF_LIBRARY_ONLY -c conformance/queue/c/conformance_runner.c -o /tmp/vq_conf.o
//!   ar crs /tmp/libvq_conf.a /tmp/vq_conf.o
//!   rustc --edition 2021 -O conformance/queue/examples/rust_ffi_skeleton.rs \
//!         -L native=/tmp -l static=vq_conf -o /tmp/rust_ffi_skeleton
//!   /tmp/rust_ffi_skeleton conformance/queue/vectors
//!
//! Cargo `build.rs` (no `cc` crate; set VQ_CONF_C_DIR to `conformance/queue/c`):
//!   use std::{env, process::Command};
//!   fn main() {
//!       let out = env::var("OUT_DIR").unwrap();
//!       let dir = env::var("VQ_CONF_C_DIR").unwrap();
//!       let src = format!("{dir}/conformance_runner.c");
//!       let hdr = format!("{dir}/conformance_runner.h");
//!       let obj = format!("{out}/conformance_runner.o");
//!       let run = |c: &mut Command| assert!(c.status().unwrap().success());
//!       run(Command::new("cc").args(["-std=c99", "-O2", "-fPIC", "-DVQ_CONF_LIBRARY_ONLY", "-c"])
//!           .args([src.as_str(), "-o", obj.as_str()]));
//!       run(Command::new("ar").args(["crs", &format!("{out}/libvq_conf.a"), obj.as_str()]));
//!       println!("cargo:rustc-link-search=native={out}");
//!       println!("cargo:rustc-link-lib=static=vq_conf");
//!       println!("cargo:rerun-if-changed={src}");
//!       println!("cargo:rerun-if-changed={hdr}");
//!       println!("cargo:rerun-if-env-changed=VQ_CONF_C_DIR");
//!   }

use std::ffi::{c_char, c_int, c_void, CString};
use std::mem::size_of;

const VQ_CONF_ABI_VERSION: c_int = 1;
const VQ_CONF_CHECK_STRUCTURAL_ONLY: u32 = 1;
const VQ_CONF_F_EVENT_IDX: u64 = 1 << 29;
const VQ_CONF_F_VERSION_1: u64 = 1 << 32;
const VQ_CONF_F_RING_PACKED: u64 = 1 << 34;
const VQ_CONF_F_IN_ORDER: u64 = 1 << 35;
const VQ_CONF_F_INDIRECT_DESC: u64 = 1 << 28;

#[repr(C)]
pub struct QueueCfg {
    pub queue_index: u16, pub queue_size: u16, pub is_packed: u8, pub device_kind: u8,
    pub features: u64, pub desc_gpa: u64, pub driver_gpa: u64, pub device_gpa: u64,
    pub ram_size: u32,
}
#[repr(C)]
pub struct UsedElem { pub id: u32, pub len: u32 }
#[repr(C)]
pub struct KickResult {
    pub irq_fired: u8, pub needs_reset: u8, pub final_used_idx: u16, pub packed_wrap_counter: u8,
    pub num_completions: u32, pub completions: [UsedElem; 256],
}
#[repr(C)]
pub struct SutOps {
    pub name: *const c_char,
    pub create: Option<unsafe extern "C" fn(*mut c_void, u32, *mut *mut c_void) -> c_int>,
    pub init_queue: Option<unsafe extern "C" fn(*mut c_void, *const QueueCfg) -> c_int>,
    pub reset_device: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub write_guest_ram: Option<unsafe extern "C" fn(*mut c_void, u64, *const u8, usize) -> c_int>,
    pub read_guest_ram: Option<unsafe extern "C" fn(*mut c_void, u64, *mut u8, usize) -> c_int>,
    pub kick_and_quiesce: Option<unsafe extern "C" fn(*mut c_void, u32, *mut KickResult) -> c_int>,
    pub destroy: Option<unsafe extern "C" fn(*mut c_void)>,
}
#[repr(C)]
pub struct RunOpts { pub struct_size: u32, pub check_flags: u32, pub supported_features: u64 }
#[repr(C)]
#[derive(Default)]
pub struct Summary {
    pub suites_checked: u32, pub vectors_checked: u32, pub vectors_skipped: u32,
    pub vectors_failed: u32, pub steps_checked: u32, pub may_dual_irq_checks: u32,
    pub twin_groups_checked: u32, pub negative_selftests_passed: u32, pub check_flags: u32,
    pub reserved: u32, pub elapsed_seconds: f64,
}

// Layout guards for 64-bit targets (x86_64 / aarch64 Linux and macOS).
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<QueueCfg>() == 48);
    assert!(size_of::<UsedElem>() == 8);
    assert!(size_of::<KickResult>() == 2060);
    assert!(size_of::<SutOps>() == 8 * size_of::<usize>());
    assert!(size_of::<RunOpts>() == 16);
    assert!(size_of::<Summary>() == 48);
};

unsafe extern "C" {
    fn vq_conf_abi_version() -> c_int;
    fn vq_conf_reference_sut_ops() -> *const SutOps;
    fn vq_conf_run_directory(ops: *const SutOps, user_ctx: *mut c_void, dir: *const c_char,
                             opts: *const RunOpts, summary_out: *mut Summary) -> c_int;
}

// ---- Device callbacks: REPLACE WITH YOUR DEVICE (these forward to the C reference). ----
fn reference() -> &'static SutOps { unsafe { &*vq_conf_reference_sut_ops() } }
unsafe extern "C" fn create(_ctx: *mut c_void, ram_size: u32, out: *mut *mut c_void) -> c_int {
    unsafe { reference().create.unwrap()(std::ptr::null_mut(), ram_size, out) }
}
unsafe extern "C" fn init_queue(h: *mut c_void, cfg: *const QueueCfg) -> c_int {
    unsafe { reference().init_queue.unwrap()(h, cfg) }
}
unsafe extern "C" fn reset_device(h: *mut c_void) -> c_int {
    unsafe { reference().reset_device.unwrap()(h) }
}
unsafe extern "C" fn write_guest_ram(h: *mut c_void, gpa: u64, src: *const u8, len: usize) -> c_int {
    unsafe { reference().write_guest_ram.unwrap()(h, gpa, src, len) }
}
unsafe extern "C" fn read_guest_ram(h: *mut c_void, gpa: u64, dst: *mut u8, len: usize) -> c_int {
    unsafe { reference().read_guest_ram.unwrap()(h, gpa, dst, len) }
}
unsafe extern "C" fn kick_and_quiesce(h: *mut c_void, off: u32, out: *mut KickResult) -> c_int {
    unsafe { reference().kick_and_quiesce.unwrap()(h, off, out) }
}
unsafe extern "C" fn destroy(h: *mut c_void) {
    unsafe { reference().destroy.unwrap()(h) }
}

fn main() {
    let dir = std::env::args().nth(1).expect("usage: rust_ffi_skeleton <vectors-dir>");
    assert_eq!(unsafe { vq_conf_abi_version() }, VQ_CONF_ABI_VERSION, "runner ABI mismatch");
    let ops = SutOps {
        name: c"rust-ffi-skeleton".as_ptr(),
        create: Some(create), init_queue: Some(init_queue), reset_device: Some(reset_device),
        write_guest_ram: Some(write_guest_ram), read_guest_ram: Some(read_guest_ram),
        kick_and_quiesce: Some(kick_and_quiesce), destroy: Some(destroy),
    };
    let opts = RunOpts {
        struct_size: size_of::<RunOpts>() as u32,
        check_flags: VQ_CONF_CHECK_STRUCTURAL_ONLY,
        // Advertise only what your device implements; other vectors are skipped.
        supported_features: VQ_CONF_F_VERSION_1 | VQ_CONF_F_EVENT_IDX | VQ_CONF_F_IN_ORDER
            | VQ_CONF_F_RING_PACKED | VQ_CONF_F_INDIRECT_DESC,
    };
    let dir = CString::new(dir).expect("path contains NUL");
    let mut s = Summary::default();
    let rc = unsafe {
        vq_conf_run_directory(&ops, std::ptr::null_mut(), dir.as_ptr(), &opts, &mut s)
    };
    println!("suites_checked={} vectors_checked={} vectors_skipped={} vectors_failed={} \
              steps_checked={} negative_selftests_passed={}",
             s.suites_checked, s.vectors_checked, s.vectors_skipped, s.vectors_failed,
             s.steps_checked, s.negative_selftests_passed);
    std::process::exit(if rc == 0 { 0 } else { 1 });
}

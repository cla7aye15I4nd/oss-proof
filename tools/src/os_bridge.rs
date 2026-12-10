//! Pure-`std` Linux x86-64 OS syscall bridge for live Lean `Core.IR` execution
//! (`oss-proof run-curl` and `cproof-curl` shim).
//!
//! Speaks Wire Protocol v1 with `cproof run-curl-worker` (`proof/Tests/IoOracle.lean`):
//! - Rust -> Lean:
//!   - `START <fuel> <argc> <h:argv0> <h:argv1> ...`
//!   - `QUIT`
//!   - `RES <fail:0|1> <num:int> <i:cnt[:v0,v1,...]> <h:bytes> <b:cnt[:hex0:hex1:...]>`
//! - Lean -> Rust:
//!   - `READY`
//!   - `REQ <op> [args...]`
//!   - `OUT <fd> <h:bytes>`
//!   - `DONE <status:ok|exit|ub|oof> <exitCode:int> <leakedHeap:nat> <h:detail_msg>`

use std::env;
use std::ffi::{c_char, c_void};
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::io::{AsRawFd, FromRawFd};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

const EINTR: i32 = 4;
const EIO: i32 = 5;
const EBADF: i32 = 9;
const ENODEV: i32 = 19;
const EINVAL: i32 = 22;
const ENOSYS: i32 = 38;

const O_RDONLY: i32 = 0o0;
const O_WRONLY: i32 = 0o1;
const O_RDWR: i32 = 0o2;
const O_CREAT: i32 = 0o100;
const O_EXCL: i32 = 0o200;
const O_TRUNC: i32 = 0o1000;
const O_APPEND: i32 = 0o2000;
const O_CLOEXEC: i32 = 0o2000000;

const F_DUPFD_CLOEXEC: i32 = 1030;
const RTLD_LAZY: i32 = 1;

const TIOCGWINSZ: u64 = 0x5413;
const FIONREAD: u64 = 0x541B;
const FIONBIO: u64 = 0x5421;

const AF_UNIX: u16 = 1;
const AF_INET: u16 = 2;
const AF_INET6: u16 = 10;
const AF_PACKET: u16 = 17;

const SYS_GETTID: i64 = 186;
const SYS_GETRANDOM: i64 = 318;

const DEFAULT_FUEL: u64 = 50_000_000;
const MAX_IO_ALLOC: usize = 16 * 1024 * 1024;
const MAX_DELIM_READ: usize = 1024 * 1024;

static TMPFILE_SEQ: AtomicU64 = AtomicU64::new(0);
static RES_QUERY_PTR: OnceLock<usize> = OnceLock::new();
static RES_SEARCH_PTR: OnceLock<usize> = OnceLock::new();

#[repr(C)]
struct PollFd {
    _fd: i32,
    _events: i16,
    revents: i16,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct EpollEvent {
    events: u32,
    data: u64,
}

#[repr(C)]
struct AddrInfo {
    ai_flags: i32,
    ai_family: i32,
    ai_socktype: i32,
    ai_protocol: i32,
    ai_addrlen: u32,
    ai_addr: *mut u8,
    ai_canonname: *mut u8,
    ai_next: *mut AddrInfo,
}

#[repr(C)]
struct IfAddrs {
    ifa_next: *mut IfAddrs,
    ifa_name: *mut u8,
    ifa_flags: u32,
    ifa_addr: *mut u8,
    ifa_netmask: *mut u8,
    _ifa_ifu: *mut u8,
    _ifa_data: *mut u8,
}

#[repr(C)]
struct Passwd {
    pw_name: *mut u8,
    pw_passwd: *mut u8,
    pw_uid: u32,
    pw_gid: u32,
    pw_gecos: *mut u8,
    pw_dir: *mut u8,
    pw_shell: *mut u8,
}

#[repr(C)]
struct GlobT {
    gl_pathc: usize,
    gl_pathv: *mut *mut u8,
    _gl_offs: usize,
    _gl_flags: i32,
    _pad: [u8; 44],
}

#[repr(C)]
struct IoVec {
    _iov_base: *mut u8,
    _iov_len: usize,
}

#[repr(C)]
struct MsgHdr {
    _msg_name: *mut u8,
    msg_namelen: u32,
    _msg_iov: *mut IoVec,
    _msg_iovlen: usize,
    _msg_control: *mut u8,
    _msg_controllen: usize,
    msg_flags: i32,
}

#[repr(C)]
struct MMsgHdr {
    msg_hdr: MsgHdr,
    msg_len: u32,
}

#[repr(C)]
struct RLimit {
    rlim_cur: u64,
    rlim_max: u64,
}

#[repr(C)]
struct TimeVal {
    tv_sec: i64,
    tv_usec: i64,
}

#[repr(C)]
struct TimeSpec {
    tv_sec: i64,
    tv_nsec: i64,
}

#[repr(C)]
struct HostEnt {
    h_name: *mut u8,
    _h_aliases: *mut *mut u8,
    h_addrtype: i32,
    h_length: i32,
    h_addr_list: *mut *mut u8,
}

#[repr(C)]
struct ServEnt {
    s_name: *mut u8,
    _s_aliases: *mut *mut u8,
    s_port: i32,
    s_proto: *mut u8,
}

type ResQueryFn = unsafe extern "C" fn(*const u8, i32, i32, *mut u8, i32) -> i32;

unsafe extern "C" {
    fn __errno_location() -> *mut i32;

    fn open(path: *const c_char, oflag: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
    fn read(fd: i32, buf: *mut c_void, count: usize) -> isize;
    fn write(fd: i32, buf: *const c_void, count: usize) -> isize;
    fn pread(fd: i32, buf: *mut u8, count: usize, offset: i64) -> isize;
    fn pwrite(fd: i32, buf: *const u8, count: usize, offset: i64) -> isize;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
    fn ftruncate(fd: i32, length: i64) -> i32;
    fn fsync(fd: i32) -> i32;
    fn flock(fd: i32, operation: i32) -> i32;
    fn dup(oldfd: i32) -> i32;
    fn dup2(oldfd: i32, newfd: i32) -> i32;
    fn pipe2(pipefd: *mut i32, flags: i32) -> i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn ioctl(fd: i32, request: u64, ...) -> i32;
    fn fsetxattr(fd: i32, name: *const u8, value: *const u8, size: usize, flags: i32) -> i32;

    fn stat(path: *const u8, buf: *mut u8) -> i32;
    fn lstat(path: *const u8, buf: *mut u8) -> i32;
    fn fstat(fd: i32, buf: *mut u8) -> i32;
    fn access(path: *const u8, mode: i32) -> i32;
    fn faccessat(dirfd: i32, path: *const u8, mode: i32, flags: i32) -> i32;
    fn chmod(path: *const u8, mode: u32) -> i32;
    fn fchmod(fd: i32, mode: u32) -> i32;
    fn unlink(path: *const u8) -> i32;
    fn rmdir(path: *const u8) -> i32;
    fn chdir(path: *const u8) -> i32;
    fn mkdir(path: *const u8, mode: u32) -> i32;
    fn link(oldpath: *const u8, newpath: *const u8) -> i32;
    fn rename(oldpath: *const u8, newpath: *const u8) -> i32;
    fn getcwd(buf: *mut u8, size: usize) -> *mut u8;
    fn realpath(path: *const u8, resolved_path: *mut u8) -> *mut u8;
    fn readlink(path: *const u8, buf: *mut u8, bufsiz: usize) -> isize;
    fn utime(filename: *const u8, times: *const u8) -> i32;
    fn utimes(filename: *const u8, times: *const u8) -> i32;
    fn futimens(fd: i32, times: *const u8) -> i32;
    fn umask(mask: u32) -> u32;
    fn mkstemp(template: *mut u8) -> i32;
    fn opendir(name: *const u8) -> *mut u8;
    fn readdir(dirp: *mut u8) -> *mut u8;
    fn closedir(dirp: *mut u8) -> i32;
    fn isatty(fd: i32) -> i32;
    fn tcgetattr(fd: i32, termios_p: *mut u8) -> i32;
    fn tcsetattr(fd: i32, optional_actions: i32, termios_p: *const u8) -> i32;
    fn eventfd(initval: u32, flags: i32) -> i32;
    fn inotify_init1(flags: i32) -> i32;
    fn inotify_add_watch(fd: i32, pathname: *const u8, mask: u32) -> i32;
    fn glob(pattern: *const u8, flags: i32, errfunc: *const u8, pglob: *mut GlobT) -> i32;
    fn globfree(pglob: *mut GlobT);

    fn socket(domain: i32, ty: i32, protocol: i32) -> i32;
    fn socketpair(domain: i32, ty: i32, protocol: i32, sv: *mut i32) -> i32;
    fn bind(sockfd: i32, addr: *const u8, addrlen: u32) -> i32;
    fn connect(sockfd: i32, addr: *const u8, addrlen: u32) -> i32;
    fn listen(sockfd: i32, backlog: i32) -> i32;
    fn shutdown(sockfd: i32, how: i32) -> i32;
    fn accept4(sockfd: i32, addr: *mut u8, addrlen: *mut u32, flags: i32) -> i32;
    fn sendto(
        sockfd: i32,
        buf: *const u8,
        len: usize,
        flags: i32,
        dest_addr: *const u8,
        addrlen: u32,
    ) -> isize;
    fn recvfrom(
        sockfd: i32,
        buf: *mut u8,
        len: usize,
        flags: i32,
        src_addr: *mut u8,
        addrlen: *mut u32,
    ) -> isize;
    fn sendmsg(sockfd: i32, msg: *const MsgHdr, flags: i32) -> isize;
    fn sendmmsg(sockfd: i32, msgvec: *mut MMsgHdr, vlen: u32, flags: i32) -> i32;
    fn recvmsg(sockfd: i32, msg: *mut MsgHdr, flags: i32) -> isize;
    fn recvmmsg(
        sockfd: i32,
        msgvec: *mut MMsgHdr,
        vlen: u32,
        flags: i32,
        timeout: *mut TimeSpec,
    ) -> i32;
    fn getsockopt(
        sockfd: i32,
        level: i32,
        optname: i32,
        optval: *mut u8,
        optlen: *mut u32,
    ) -> i32;
    fn setsockopt(
        sockfd: i32,
        level: i32,
        optname: i32,
        optval: *const u8,
        optlen: u32,
    ) -> i32;
    fn getsockname(sockfd: i32, addr: *mut u8, addrlen: *mut u32) -> i32;
    fn getpeername(sockfd: i32, addr: *mut u8, addrlen: *mut u32) -> i32;
    fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
    fn select(
        nfds: i32,
        readfds: *mut u8,
        writefds: *mut u8,
        exceptfds: *mut u8,
        timeout: *mut TimeVal,
    ) -> i32;
    fn epoll_create1(flags: i32) -> i32;
    fn epoll_ctl(epfd: i32, op: i32, fd: i32, event: *mut EpollEvent) -> i32;
    fn epoll_wait(epfd: i32, events: *mut EpollEvent, maxevents: i32, timeout: i32) -> i32;

    fn getaddrinfo(
        node: *const u8,
        service: *const u8,
        hints: *const AddrInfo,
        res: *mut *mut AddrInfo,
    ) -> i32;
    fn freeaddrinfo(res: *mut AddrInfo);
    fn getnameinfo(
        addr: *const u8,
        addrlen: u32,
        host: *mut u8,
        hostlen: u32,
        serv: *mut u8,
        servlen: u32,
        flags: i32,
    ) -> i32;
    fn getifaddrs(ifap: *mut *mut IfAddrs) -> i32;
    fn freeifaddrs(ifa: *mut IfAddrs);
    fn if_nametoindex(ifname: *const u8) -> u32;
    fn if_indextoname(ifindex: u32, ifname: *mut u8) -> *mut u8;
    fn gethostname(name: *mut u8, len: usize) -> i32;
    fn gethostbyname(name: *const u8) -> *mut HostEnt;
    fn gethostbyaddr(addr: *const u8, len: u32, ty: i32) -> *mut HostEnt;
    fn getservbyname(name: *const u8, proto: *const u8) -> *mut ServEnt;
    fn getservbyport(port: i32, proto: *const u8) -> *mut ServEnt;

    fn time(tloc: *mut i64) -> i64;
    fn gettimeofday(tv: *mut TimeVal, tz: *mut u8) -> i32;
    fn clock_gettime(clk_id: i32, tp: *mut TimeSpec) -> i32;
    fn nanosleep(req: *const TimeSpec, rem: *mut TimeSpec) -> i32;
    fn setenv(name: *const u8, value: *const u8, overwrite: i32) -> i32;
    fn unsetenv(name: *const u8) -> i32;
    fn getpid() -> i32;
    fn getppid() -> i32;
    fn getuid() -> u32;
    fn geteuid() -> u32;
    fn getgid() -> u32;
    fn getegid() -> u32;
    fn getpwuid_r(
        uid: u32,
        pwd: *mut Passwd,
        buf: *mut u8,
        buflen: usize,
        result: *mut *mut Passwd,
    ) -> i32;
    fn getpwnam_r(
        name: *const u8,
        pwd: *mut Passwd,
        buf: *mut u8,
        buflen: usize,
        result: *mut *mut Passwd,
    ) -> i32;
    fn sysconf(name: i32) -> i64;
    fn uname(buf: *mut u8) -> i32;
    fn getrlimit(resource: i32, rlim: *mut RLimit) -> i32;
    fn getrandom(buf: *mut u8, buflen: usize, flags: u32) -> isize;
    fn syscall(num: i64, ...) -> i64;
    fn free(ptr: *mut c_void);
    fn dlopen(filename: *const u8, flags: i32) -> *mut u8;
    fn dlsym(handle: *mut u8, symbol: *const u8) -> *mut u8;
}

// ---------------------------------------------------------------------------
// Wire Protocol v1 Codec Helpers
// ---------------------------------------------------------------------------

/// Encode raw bytes as lowercase ASCII hex.
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode even-length ASCII hex into raw bytes.
pub fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    let raw = s.as_bytes();
    if raw.len() % 2 != 0 {
        return Err(format!("odd-length hex string ({} chars)", raw.len()));
    }
    let hex_val = |b: u8| -> Result<u8, String> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(format!("invalid hex byte 0x{b:02x}")),
        }
    };
    let mut out = Vec::with_capacity(raw.len() / 2);
    let mut i = 0;
    while i < raw.len() {
        let hi = hex_val(raw[i])?;
        let lo = hex_val(raw[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

/// Parse an optional wire byte argument (`nil` or `h:<hex>`).
pub(crate) fn parse_opt_bytes(tok: &str) -> Result<Option<Vec<u8>>, String> {
    if tok == "nil" {
        return Ok(None);
    }
    match tok.strip_prefix("h:") {
        Some(hex) => Ok(Some(decode_hex(hex)?)),
        None => Err(format!("expected `nil` or `h:<hex>`, got `{tok}`")),
    }
}

fn parse_req_bytes(tok: &str) -> Result<Vec<u8>, String> {
    match tok.strip_prefix("h:") {
        Some(hex) => decode_hex(hex),
        None => Err(format!("expected `h:<hex>`, got `{tok}`")),
    }
}

/// Parse a wire integer list (`i:0` or `i:N:v0,v1,...`).
pub(crate) fn parse_int_list(tok: &str) -> Result<Vec<i64>, String> {
    let rest = tok
        .strip_prefix("i:")
        .ok_or_else(|| format!("expected `i:...`, got `{tok}`"))?;
    if rest == "0" {
        return Ok(Vec::new());
    }
    let (cnt_s, vals_s) = rest
        .split_once(':')
        .ok_or_else(|| format!("malformed int list `{tok}`"))?;
    let cnt: usize = cnt_s
        .parse()
        .map_err(|_| format!("invalid int list count `{cnt_s}`"))?;
    if cnt == 0 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(cnt);
    for item in vals_s.split(',') {
        out.push(parse_i64(item)?);
    }
    if out.len() != cnt {
        return Err(format!(
            "int list count mismatch: header {cnt}, parsed {}",
            out.len()
        ));
    }
    Ok(out)
}

/// Parse a wire byte-buffer list (`b:0` or `b:N:<hex0>:<hex1>:...`).
pub(crate) fn parse_bytes_list(tok: &str) -> Result<Vec<Vec<u8>>, String> {
    let rest = tok
        .strip_prefix("b:")
        .ok_or_else(|| format!("expected `b:...`, got `{tok}`"))?;
    if rest == "0" {
        return Ok(Vec::new());
    }
    let (cnt_s, vals_s) = rest
        .split_once(':')
        .ok_or_else(|| format!("malformed bytes list `{tok}`"))?;
    let cnt: usize = cnt_s
        .parse()
        .map_err(|_| format!("invalid bytes list count `{cnt_s}`"))?;
    if cnt == 0 {
        return Ok(Vec::new());
    }
    let parts: Vec<&str> = vals_s.split(':').collect();
    if parts.len() != cnt {
        return Err(format!(
            "bytes list count mismatch: header {cnt}, parsed {}",
            parts.len()
        ));
    }
    let mut out = Vec::with_capacity(cnt);
    for p in parts {
        out.push(decode_hex(p)?);
    }
    Ok(out)
}

/// Format a `RES` wire line matching `proof/Tests/IoOracle.lean` byte-for-byte.
pub(crate) fn format_res(
    fail: bool,
    num: i64,
    nums: &[i64],
    bytes: &[u8],
    bytes_list: &[Vec<u8>],
) -> String {
    let fail_s = if fail { "1" } else { "0" };
    let nums_s = if nums.is_empty() {
        "i:0".to_string()
    } else {
        let joined = nums
            .iter()
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",");
        format!("i:{}:{joined}", nums.len())
    };
    let bytes_s = format!("h:{}", encode_hex(bytes));
    let blist_s = if bytes_list.is_empty() {
        "b:0".to_string()
    } else {
        let joined = bytes_list
            .iter()
            .map(|b| encode_hex(b))
            .collect::<Vec<_>>()
            .join(":");
        format!("b:{}:{joined}", bytes_list.len())
    };
    format!("RES {fail_s} {num} {nums_s} {bytes_s} {blist_s}")
}

/// JSON-quote a string (shared helper for JSONL/summary output).
pub(crate) fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn res_ok(num: i64) -> String {
    format_res(false, num, &[], &[], &[])
}

fn res_ok_bytes(num: i64, bytes: &[u8]) -> String {
    format_res(false, num, &[], bytes, &[])
}

fn res_ok_nums(num: i64, nums: &[i64]) -> String {
    format_res(false, num, nums, &[], &[])
}

fn res_err(err: i32) -> String {
    format_res(true, -1, &[err as i64], &[], &[])
}

fn last_errno() -> i32 {
    unsafe { *__errno_location() }
}

fn set_errno(val: i32) {
    unsafe {
        *__errno_location() = val;
    }
}

fn res_errno() -> String {
    let e = last_errno();
    res_err(if e != 0 { e } else { EIO })
}

fn parse_i32(tok: &str) -> Result<i32, String> {
    if let Ok(v) = tok.parse::<i32>() {
        return Ok(v);
    }
    if let Ok(v) = tok.parse::<i64>() {
        return Ok(v as i32);
    }
    if let Ok(v) = tok.parse::<u64>() {
        return Ok(v as i32);
    }
    Err(format!("invalid i32 `{tok}`"))
}

fn parse_u32(tok: &str) -> Result<u32, String> {
    if let Ok(v) = tok.parse::<u32>() {
        return Ok(v);
    }
    if let Ok(v) = tok.parse::<i64>() {
        return Ok(v as u32);
    }
    if let Ok(v) = tok.parse::<u64>() {
        return Ok(v as u32);
    }
    Err(format!("invalid u32 `{tok}`"))
}

fn parse_i64(tok: &str) -> Result<i64, String> {
    if let Ok(v) = tok.parse::<i64>() {
        return Ok(v);
    }
    if let Ok(v) = tok.parse::<u64>() {
        return Ok(v as i64);
    }
    Err(format!("invalid i64 `{tok}`"))
}

fn parse_u64(tok: &str) -> Result<u64, String> {
    if let Ok(v) = tok.parse::<u64>() {
        return Ok(v);
    }
    if let Ok(v) = tok.parse::<i64>() {
        return Ok(v as u64);
    }
    Err(format!("invalid u64 `{tok}`"))
}

fn parse_usize(tok: &str) -> Result<usize, String> {
    if let Ok(v) = tok.parse::<usize>() {
        return Ok(v);
    }
    if let Ok(v) = tok.parse::<i64>() {
        if v >= 0 {
            return Ok(v as usize);
        }
    }
    Err(format!("invalid usize `{tok}`"))
}

fn to_cstr(bytes: &[u8]) -> Vec<u8> {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    let mut out = Vec::with_capacity(end + 1);
    out.extend_from_slice(&bytes[..end]);
    out.push(0);
    out
}

fn cstr_prefix(buf: &[u8]) -> &[u8] {
    let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    &buf[..end]
}

unsafe fn from_cstr_ptr(ptr: *const u8) -> Vec<u8> {
    if ptr.is_null() {
        return Vec::new();
    }
    let mut len = 0usize;
    while len < 65536 {
        if *ptr.add(len) == 0 {
            break;
        }
        len += 1;
    }
    std::slice::from_raw_parts(ptr, len).to_vec()
}

unsafe fn sockaddr_bytes_from_ptr(ptr: *const u8) -> Vec<u8> {
    if ptr.is_null() {
        return Vec::new();
    }
    let fam_bytes = [*ptr, *ptr.add(1)];
    let sa_family = u16::from_ne_bytes(fam_bytes);
    let len = match sa_family {
        AF_INET => 16,
        AF_INET6 => 28,
        AF_PACKET => 20,
        AF_UNIX => 110,
        _ => 16,
    };
    std::slice::from_raw_parts(ptr, len).to_vec()
}

fn parse_fopen_mode(mode: &[u8]) -> Result<i32, i32> {
    let first = *mode.first().ok_or(EINVAL)?;
    let has_plus = mode.contains(&b'+');
    let mut flags = match first {
        b'r' => {
            if has_plus {
                O_RDWR
            } else {
                O_RDONLY
            }
        }
        b'w' => {
            if has_plus {
                O_RDWR | O_CREAT | O_TRUNC
            } else {
                O_WRONLY | O_CREAT | O_TRUNC
            }
        }
        b'a' => {
            if has_plus {
                O_RDWR | O_CREAT | O_APPEND
            } else {
                O_WRONLY | O_CREAT | O_APPEND
            }
        }
        _ => return Err(EINVAL),
    };
    if mode.contains(&b'e') {
        flags |= O_CLOEXEC;
    }
    if mode.contains(&b'x') {
        flags |= O_EXCL;
    }
    Ok(flags)
}

fn write_all_fd(fd: i32, data: &[u8]) -> Result<(), i32> {
    let mut off = 0usize;
    while off < data.len() {
        let n = unsafe { write(fd, data[off..].as_ptr() as *const c_void, data.len() - off) };
        if n < 0 {
            let e = last_errno();
            if e == EINTR {
                continue;
            }
            return Err(if e != 0 { e } else { EIO });
        }
        if n == 0 {
            return Err(EIO);
        }
        off += n as usize;
    }
    Ok(())
}

fn lookup_resolv_sym(names: &[&[u8]]) -> usize {
    unsafe {
        let libs: &[*const u8] = &[b"libresolv.so.2\0".as_ptr(), std::ptr::null()];
        for &lib in libs {
            let handle = dlopen(lib, RTLD_LAZY);
            if handle.is_null() {
                continue;
            }
            for &sym in names {
                let p = dlsym(handle, sym.as_ptr());
                if !p.is_null() {
                    return p as usize;
                }
            }
        }
        0
    }
}

fn resolve_res_fn(search: bool) -> Option<ResQueryFn> {
    let addr = if search {
        *RES_SEARCH_PTR.get_or_init(|| lookup_resolv_sym(&[b"__res_search\0", b"res_search\0"]))
    } else {
        *RES_QUERY_PTR.get_or_init(|| lookup_resolv_sym(&[b"__res_query\0", b"res_query\0"]))
    };
    if addr == 0 {
        None
    } else {
        Some(unsafe { std::mem::transmute::<*const (), ResQueryFn>(addr as *const ()) })
    }
}

fn pack_hostent(he: *const HostEnt) -> String {
    if he.is_null() {
        return format_res(true, 2, &[1], &[], &[]);
    }
    unsafe {
        let r = &*he;
        let h_name = from_cstr_ptr(r.h_name);
        let h_type = r.h_addrtype as i64;
        let h_len = r.h_length.clamp(0, 64) as usize;
        let mut bl = Vec::new();
        bl.push(h_name);
        if !r.h_addr_list.is_null() && h_len > 0 {
            for i in 0..16 {
                let ap = *r.h_addr_list.add(i);
                if ap.is_null() {
                    break;
                }
                bl.push(std::slice::from_raw_parts(ap, h_len).to_vec());
            }
        }
        format_res(false, 0, &[h_type, h_len as i64], &[], &bl)
    }
}

fn pack_servent(se: *const ServEnt) -> String {
    if se.is_null() {
        return format_res(true, 2, &[], &[], &[]);
    }
    unsafe {
        let r = &*se;
        let s_name = from_cstr_ptr(r.s_name);
        let s_proto = from_cstr_ptr(r.s_proto);
        let s_port = r.s_port as i64;
        format_res(false, s_port, &[s_port], &[], &[s_name, s_proto])
    }
}

fn pack_passwd(pwd: &Passwd) -> String {
    unsafe {
        let name = from_cstr_ptr(pwd.pw_name);
        let passwd = from_cstr_ptr(pwd.pw_passwd);
        let gecos = from_cstr_ptr(pwd.pw_gecos);
        let dir = from_cstr_ptr(pwd.pw_dir);
        let shell = from_cstr_ptr(pwd.pw_shell);
        format_res(
            false,
            0,
            &[pwd.pw_uid as i64, pwd.pw_gid as i64],
            &[],
            &[name, passwd, gecos, dir, shell],
        )
    }
}

fn fd_is_protected(fd: i32, protected_fd: i32) -> bool {
    protected_fd >= 0 && fd == protected_fd
}

// ---------------------------------------------------------------------------
// Syscall Dispatch (~85 POSIX / Linux opcodes)
// ---------------------------------------------------------------------------

/// Execute one wire-protocol syscall `REQ <op> [args...]` against the host Linux OS
/// and return the formatted `RES ...` line. Protects `protected_fd` from accidental closure/use.
pub fn execute_syscall(op: &str, args: &[&str], protected_fd: i32) -> String {
    match exec_syscall_inner(op, args, protected_fd) {
        Ok(reply) => reply,
        Err(err) => res_err(err),
    }
}

fn arg_str<'a>(args: &'a [&'a str], idx: usize) -> Result<&'a str, i32> {
    args.get(idx).copied().ok_or(EINVAL)
}

fn exec_syscall_inner(op: &str, args: &[&str], protected_fd: i32) -> Result<String, i32> {
    match op {
        // ---- <stdio.h> stream helpers ----
        "fopen" | "fopen64" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mode = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let flags = parse_fopen_mode(&mode)?;
            let cpath = to_cstr(&path);
            let fd = unsafe { open(cpath.as_ptr() as *const c_char, flags, 0o666u32) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "freopen" | "freopen64" => {
            let (oldfd, path_opt, mode) = if args.len() == 2 {
                (
                    -1,
                    parse_opt_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?,
                    parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?,
                )
            } else {
                let a0 = arg_str(args, 0)?;
                if a0 == "nil" || a0.starts_with("h:") {
                    (
                        parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?,
                        parse_opt_bytes(a0).map_err(|_| EINVAL)?,
                        parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?,
                    )
                } else {
                    (
                        parse_i32(a0).map_err(|_| EINVAL)?,
                        parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?,
                        parse_req_bytes(arg_str(args, 2)?).map_err(|_| EINVAL)?,
                    )
                }
            };
            let flags = parse_fopen_mode(&mode)?;
            match path_opt {
                None => Ok(res_ok(oldfd as i64)),
                Some(path) => {
                    if oldfd >= 3 && !fd_is_protected(oldfd, protected_fd) {
                        let _ = unsafe { close(oldfd) };
                    }
                    let cpath = to_cstr(&path);
                    let fd = unsafe { open(cpath.as_ptr() as *const c_char, flags, 0o666u32) };
                    Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
                }
            }
        }
        "read_delim" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let maxcnt = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let delim = (parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)? & 0xFF) as u8;
            let cap = if maxcnt == 0 {
                MAX_DELIM_READ
            } else {
                maxcnt.min(MAX_IO_ALLOC)
            };
            let mut buf = Vec::new();
            let mut byte = 0u8;
            while buf.len() < cap {
                let n = unsafe { read(fd, &mut byte as *mut u8 as *mut c_void, 1) };
                if n == 1 {
                    buf.push(byte);
                    if byte == delim {
                        break;
                    }
                } else if n == 0 {
                    break;
                } else {
                    let e = last_errno();
                    if e == EINTR {
                        continue;
                    }
                    if buf.is_empty() {
                        return Err(if e != 0 { e } else { EIO });
                    }
                    break;
                }
            }
            Ok(res_ok_bytes(buf.len() as i64, &buf))
        }
        "tmpfile" => {
            let pid = unsafe { getpid() };
            for _ in 0..32 {
                let seq = TMPFILE_SEQ.fetch_add(1, Ordering::Relaxed);
                let path = format!("/tmp/cproof_tmp_{pid}_{seq}\0");
                let fd = unsafe {
                    open(
                        path.as_ptr() as *const c_char,
                        O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC,
                        0o600u32,
                    )
                };
                if fd >= 0 {
                    let _ = unsafe { unlink(path.as_ptr()) };
                    return Ok(res_ok(fd as i64));
                }
                if last_errno() != 17 {
                    return Ok(res_errno());
                }
            }
            Ok(res_errno())
        }
        "fflush" => Ok(res_ok(0)),

        // ---- POSIX file descriptors ----
        "open" | "open64" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let mode = match args.get(2) {
                Some(&m) => parse_u32(m).map_err(|_| EINVAL)?,
                None => 0o666,
            };
            let cpath = to_cstr(&path);
            let fd = unsafe { open(cpath.as_ptr() as *const c_char, flags, mode) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "close" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd < 0 || fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let r = unsafe { close(fd) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "read" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let cnt = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            if cnt == 0 {
                let mut dummy = 0u8;
                let n = unsafe { read(fd, &mut dummy as *mut u8 as *mut c_void, 0) };
                return Ok(if n >= 0 {
                    res_ok_bytes(0, &[])
                } else {
                    res_errno()
                });
            }
            let cap = cnt.min(MAX_IO_ALLOC);
            let mut buf = vec![0u8; cap];
            let n = unsafe { read(fd, buf.as_mut_ptr() as *mut c_void, cap) };
            Ok(if n >= 0 {
                res_ok_bytes(n as i64, &buf[..n as usize])
            } else {
                res_errno()
            })
        }
        "write" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let data = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let n = loop {
                let r = unsafe { write(fd, data.as_ptr() as *const c_void, data.len()) };
                if r < 0 && last_errno() == EINTR {
                    continue;
                }
                break r;
            };
            Ok(if n >= 0 { res_ok(n as i64) } else { res_errno() })
        }
        "write_all" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let data = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            write_all_fd(fd, &data)?;
            Ok(res_ok(data.len() as i64))
        }
        "pread" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let cnt = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let off = parse_i64(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let cap = cnt.min(MAX_IO_ALLOC);
            let mut buf = vec![0u8; cap.max(1)];
            let n = unsafe { pread(fd, buf.as_mut_ptr(), cap, off) };
            Ok(if n >= 0 {
                res_ok_bytes(n as i64, &buf[..n as usize])
            } else {
                res_errno()
            })
        }
        "pwrite" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let a1 = arg_str(args, 1)?;
            let a2 = arg_str(args, 2)?;
            let (data, off) = if a1.starts_with("h:") {
                (
                    parse_req_bytes(a1).map_err(|_| EINVAL)?,
                    parse_i64(a2).map_err(|_| EINVAL)?,
                )
            } else {
                (
                    parse_req_bytes(a2).map_err(|_| EINVAL)?,
                    parse_i64(a1).map_err(|_| EINVAL)?,
                )
            };
            let n = unsafe { pwrite(fd, data.as_ptr(), data.len(), off) };
            Ok(if n >= 0 { res_ok(n as i64) } else { res_errno() })
        }
        "lseek" | "lseek64" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let off = parse_i64(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let whence = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let r = unsafe { lseek(fd, off, whence) };
            Ok(if r >= 0 { res_ok(r) } else { res_errno() })
        }
        "ftruncate" | "ftruncate64" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let len = parse_i64(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { ftruncate(fd, len) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "fsync" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let r = unsafe { fsync(fd) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "flock" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let op_arg = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { flock(fd, op_arg) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "dup" => {
            let oldfd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(oldfd, protected_fd) {
                return Err(EBADF);
            }
            let r = unsafe { dup(oldfd) };
            Ok(if r >= 0 { res_ok(r as i64) } else { res_errno() })
        }
        "dup2" => {
            let oldfd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let newfd = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            if fd_is_protected(oldfd, protected_fd) || fd_is_protected(newfd, protected_fd) {
                return Err(EBADF);
            }
            let r = unsafe { dup2(oldfd, newfd) };
            Ok(if r >= 0 { res_ok(r as i64) } else { res_errno() })
        }
        "pipe" | "pipe2" => {
            let flags = match args.first() {
                Some(&f) => parse_i32(f).map_err(|_| EINVAL)?,
                None => 0,
            };
            let mut fds = [0i32; 2];
            let r = unsafe { pipe2(fds.as_mut_ptr(), flags) };
            Ok(if r == 0 {
                res_ok_nums(0, &[fds[0] as i64, fds[1] as i64])
            } else {
                res_errno()
            })
        }
        "fcntl" | "fcntl64" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let cmd = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            if matches!(cmd, 5..=7) {
                if let Some(&tok) = args.get(2) {
                    if tok.starts_with("h:") {
                        let raw = parse_req_bytes(tok).map_err(|_| EINVAL)?;
                        let mut flk = [0u8; 32];
                        let n = raw.len().min(32);
                        flk[..n].copy_from_slice(&raw[..n]);
                        let r = unsafe { fcntl(fd, cmd, flk.as_mut_ptr()) };
                        return Ok(if r >= 0 {
                            res_ok_bytes(r as i64, &flk)
                        } else {
                            res_errno()
                        });
                    }
                }
            }
            let arg = match args.get(2) {
                Some(&a) => parse_i64(a).map_err(|_| EINVAL)?,
                None => 0,
            };
            let r = unsafe { fcntl(fd, cmd, arg) };
            Ok(if r >= 0 { res_ok(r as i64) } else { res_errno() })
        }
        "ioctl" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let req = parse_u64(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let in_bytes = match args.get(2) {
                Some(&tok) => parse_opt_bytes(tok).map_err(|_| EINVAL)?,
                None => None,
            };
            match req {
                FIONBIO => {
                    let mut val: i32 = match in_bytes.as_deref() {
                        Some(b) if b.len() >= 4 => i32::from_ne_bytes([b[0], b[1], b[2], b[3]]),
                        _ => 0,
                    };
                    let r = unsafe { ioctl(fd, FIONBIO, &mut val as *mut i32) };
                    Ok(if r >= 0 { res_ok(r as i64) } else { res_errno() })
                }
                FIONREAD => {
                    let mut val: i32 = 0;
                    let r = unsafe { ioctl(fd, FIONREAD, &mut val as *mut i32) };
                    Ok(if r >= 0 {
                        res_ok_bytes(r as i64, &val.to_ne_bytes())
                    } else {
                        res_errno()
                    })
                }
                TIOCGWINSZ => {
                    let mut ws = [0u8; 8];
                    let r = unsafe { ioctl(fd, TIOCGWINSZ, ws.as_mut_ptr()) };
                    Ok(if r >= 0 {
                        res_ok_bytes(r as i64, &ws)
                    } else {
                        res_errno()
                    })
                }
                _ => {
                    let mut scratch = [0u8; 64];
                    let in_len = if let Some(ref b) = in_bytes {
                        let n = b.len().min(64);
                        scratch[..n].copy_from_slice(&b[..n]);
                        n
                    } else {
                        0
                    };
                    let ptr = if in_bytes.is_some() {
                        scratch.as_mut_ptr()
                    } else {
                        std::ptr::null_mut()
                    };
                    let r = unsafe { ioctl(fd, req, ptr) };
                    if r < 0 {
                        Ok(res_errno())
                    } else if let Some(ref orig) = in_bytes {
                        if in_len > 0 && &scratch[..in_len] != &orig[..in_len] {
                            Ok(res_ok_bytes(r as i64, &scratch[..in_len]))
                        } else {
                            Ok(res_ok(r as i64))
                        }
                    } else {
                        Ok(res_ok(r as i64))
                    }
                }
            }
        }
        "fsetxattr" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let name = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let val = parse_opt_bytes(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let (vptr, vlen) = match &val {
                Some(v) => (v.as_ptr(), v.len()),
                None => (std::ptr::null(), 0),
            };
            let r = unsafe { fsetxattr(fd, cname.as_ptr(), vptr, vlen, flags) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }

        // ---- Filesystem, directories, TTY & Linux events ----
        "stat" | "stat64" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let mut st = [0u8; 144];
            let r = unsafe { stat(cpath.as_ptr(), st.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_bytes(0, &st)
            } else {
                res_errno()
            })
        }
        "lstat" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let mut st = [0u8; 144];
            let r = unsafe { lstat(cpath.as_ptr(), st.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_bytes(0, &st)
            } else {
                res_errno()
            })
        }
        "fstat" | "fstat64" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut st = [0u8; 144];
            let r = unsafe { fstat(fd, st.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_bytes(0, &st)
            } else {
                res_errno()
            })
        }
        "access" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mode = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { access(cpath.as_ptr(), mode) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "faccessat" => {
            let dirfd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let path = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let mode = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { faccessat(dirfd, cpath.as_ptr(), mode, flags) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "chmod" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mode = parse_u32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { chmod(cpath.as_ptr(), mode) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "fchmod" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mode = parse_u32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { fchmod(fd, mode) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "unlink" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { unlink(cpath.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "rmdir" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { rmdir(cpath.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "chdir" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { chdir(cpath.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "mkdir" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mode = parse_u32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let r = unsafe { mkdir(cpath.as_ptr(), mode) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "link" => {
            let oldp = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let newp = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cold = to_cstr(&oldp);
            let cnew = to_cstr(&newp);
            let r = unsafe { link(cold.as_ptr(), cnew.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "rename" => {
            let oldp = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let newp = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cold = to_cstr(&oldp);
            let cnew = to_cstr(&newp);
            let r = unsafe { rename(cold.as_ptr(), cnew.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "getcwd" => {
            let req_sz = args
                .first()
                .and_then(|s| parse_usize(s).ok())
                .unwrap_or(4096)
                .clamp(4096, 65536);
            let mut buf = vec![0u8; req_sz];
            let p = unsafe { getcwd(buf.as_mut_ptr(), buf.len()) };
            Ok(if !p.is_null() {
                res_ok_bytes(0, cstr_prefix(&buf))
            } else {
                res_errno()
            })
        }
        "realpath" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let p = unsafe { realpath(cpath.as_ptr(), std::ptr::null_mut()) };
            if p.is_null() {
                return Ok(res_errno());
            }
            let out = unsafe { from_cstr_ptr(p) };
            unsafe { free(p as *mut c_void) };
            Ok(res_ok_bytes(0, &out))
        }
        "readlink" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cap = args
                .get(1)
                .and_then(|s| parse_usize(s).ok())
                .unwrap_or(4096)
                .clamp(1, 65536);
            let cpath = to_cstr(&path);
            let mut buf = vec![0u8; cap];
            let n = unsafe { readlink(cpath.as_ptr(), buf.as_mut_ptr(), cap) };
            Ok(if n >= 0 {
                res_ok_bytes(n as i64, &buf[..n as usize])
            } else {
                res_errno()
            })
        }
        "utime" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let mut raw = [0u8; 16];
            let ptr = if args.len() >= 3 {
                let actime = parse_i64(arg_str(args, 1)?).map_err(|_| EINVAL)?;
                let modtime = parse_i64(arg_str(args, 2)?).map_err(|_| EINVAL)?;
                raw[0..8].copy_from_slice(&actime.to_ne_bytes());
                raw[8..16].copy_from_slice(&modtime.to_ne_bytes());
                raw.as_ptr()
            } else if let Some(b) = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)? {
                let n = b.len().min(16);
                raw[..n].copy_from_slice(&b[..n]);
                raw.as_ptr()
            } else {
                std::ptr::null()
            };
            let r = unsafe { utime(cpath.as_ptr(), ptr) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "utimes" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let mut raw = [0u8; 32];
            let ptr = if args.len() >= 5 {
                for k in 0..4 {
                    let v = parse_i64(arg_str(args, 1 + k)?).map_err(|_| EINVAL)?;
                    raw[k * 8..(k + 1) * 8].copy_from_slice(&v.to_ne_bytes());
                }
                raw.as_ptr()
            } else if let Some(b) = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)? {
                let n = b.len().min(32);
                raw[..n].copy_from_slice(&b[..n]);
                raw.as_ptr()
            } else {
                std::ptr::null()
            };
            let r = unsafe { utimes(cpath.as_ptr(), ptr) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "futimens" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut raw = [0u8; 32];
            let ptr = if args.len() >= 5 {
                for k in 0..4 {
                    let v = parse_i64(arg_str(args, 1 + k)?).map_err(|_| EINVAL)?;
                    raw[k * 8..(k + 1) * 8].copy_from_slice(&v.to_ne_bytes());
                }
                raw.as_ptr()
            } else if let Some(b) = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)? {
                let n = b.len().min(32);
                raw[..n].copy_from_slice(&b[..n]);
                raw.as_ptr()
            } else {
                std::ptr::null()
            };
            let r = unsafe { futimens(fd, ptr) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "umask" => {
            let m = parse_u32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let old = unsafe { umask(m) };
            Ok(res_ok(old as i64))
        }
        "mkstemp" => {
            let tmpl = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut ctmpl = to_cstr(&tmpl);
            let fd = unsafe { mkstemp(ctmpl.as_mut_ptr()) };
            Ok(if fd >= 0 {
                res_ok_bytes(fd as i64, cstr_prefix(&ctmpl))
            } else {
                res_errno()
            })
        }
        "opendir" => {
            let path = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let dirp = unsafe { opendir(cpath.as_ptr()) };
            if dirp.is_null() {
                return Ok(res_errno());
            }
            let mut entries = Vec::new();
            loop {
                let ent = unsafe { readdir(dirp) };
                if ent.is_null() {
                    break;
                }
                // On Linux x86-64, struct dirent::d_name starts at byte offset 19.
                let name = unsafe { from_cstr_ptr(ent.add(19)) };
                entries.push(name);
            }
            let _ = unsafe { closedir(dirp) };
            Ok(format_res(false, entries.len() as i64, &[], &[], &entries))
        }
        "isatty" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            set_errno(0);
            let r = unsafe { isatty(fd) };
            if r == 1 {
                Ok(res_ok(1))
            } else {
                let e = last_errno();
                Ok(format_res(false, 0, &[e as i64], &[], &[]))
            }
        }
        "tcgetattr" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut t = [0u8; 60];
            let r = unsafe { tcgetattr(fd, t.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_bytes(0, &t)
            } else {
                res_errno()
            })
        }
        "tcsetattr" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let actions = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let raw = parse_req_bytes(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let mut t = [0u8; 60];
            let n = raw.len().min(60);
            t[..n].copy_from_slice(&raw[..n]);
            let r = unsafe { tcsetattr(fd, actions, t.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "eventfd" => {
            let initval = parse_u32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let fd = unsafe { eventfd(initval, flags) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "inotify_init1" => {
            let flags = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let fd = unsafe { inotify_init1(flags) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "inotify_add_watch" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let path = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let mask = parse_u32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let cpath = to_cstr(&path);
            let wd = unsafe { inotify_add_watch(fd, cpath.as_ptr(), mask) };
            Ok(if wd >= 0 { res_ok(wd as i64) } else { res_errno() })
        }
        "glob" => {
            let pat = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cpat = to_cstr(&pat);
            let mut g = GlobT {
                gl_pathc: 0,
                gl_pathv: std::ptr::null_mut(),
                _gl_offs: 0,
                _gl_flags: 0,
                _pad: [0u8; 44],
            };
            // Mask out GLOB_DOOFFS (8) and GLOB_APPEND (32); Lean applies gl_offs itself.
            let rc = unsafe { glob(cpat.as_ptr(), flags & !(8 | 32), std::ptr::null(), &mut g) };
            if rc == 0 {
                let mut paths = Vec::with_capacity(g.gl_pathc);
                if !g.gl_pathv.is_null() {
                    for i in 0..g.gl_pathc {
                        let sp = unsafe { *g.gl_pathv.add(i) };
                        if !sp.is_null() {
                            paths.push(unsafe { from_cstr_ptr(sp) });
                        }
                    }
                }
                unsafe { globfree(&mut g) };
                Ok(format_res(false, 0, &[], &[], &paths))
            } else if rc == 3 {
                // GLOB_NOMATCH: return empty match list with fail=0 so Lean returns GLOB_NOMATCH.
                unsafe { globfree(&mut g) };
                Ok(format_res(false, 3, &[], &[], &[]))
            } else {
                unsafe { globfree(&mut g) };
                Ok(format_res(true, rc as i64, &[], &[], &[]))
            }
        }

        // ---- Sockets, polling, DNS, interfaces & resolver ----
        "socket" => {
            let dom = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let ty = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let proto = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let fd = unsafe { socket(dom, ty, proto) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "socketpair" => {
            let dom = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let ty = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let proto = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let mut sv = [0i32; 2];
            let r = unsafe { socketpair(dom, ty, proto, sv.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_nums(0, &[sv[0] as i64, sv[1] as i64])
            } else {
                res_errno()
            })
        }
        "bind" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let sa = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { bind(fd, sa.as_ptr(), sa.len() as u32) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "connect" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let sa = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { connect(fd, sa.as_ptr(), sa.len() as u32) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "listen" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let backlog = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { listen(fd, backlog) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "shutdown" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let how = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let r = unsafe { shutdown(fd, how) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "accept" | "accept4" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let flags = if op == "accept4" {
                args.get(1)
                    .map(|s| parse_i32(s).map_err(|_| EINVAL))
                    .transpose()?
                    .unwrap_or(0)
            } else {
                0
            };
            let mut sa = [0u8; 128];
            let mut salen: u32 = 128;
            let cfd = unsafe { accept4(fd, sa.as_mut_ptr(), &mut salen as *mut u32, flags) };
            Ok(if cfd >= 0 {
                let used = (salen as usize).min(128);
                res_ok_bytes(cfd as i64, &sa[..used])
            } else {
                res_errno()
            })
        }
        "send" | "sendto" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let a1 = arg_str(args, 1)?;
            let a2 = arg_str(args, 2)?;
            let (data, flags) = if a1.starts_with("h:") {
                (
                    parse_req_bytes(a1).map_err(|_| EINVAL)?,
                    parse_i32(a2).map_err(|_| EINVAL)?,
                )
            } else {
                (
                    parse_req_bytes(a2).map_err(|_| EINVAL)?,
                    parse_i32(a1).map_err(|_| EINVAL)?,
                )
            };
            let dest = match args.get(3) {
                Some(&tok) => parse_opt_bytes(tok).map_err(|_| EINVAL)?,
                None => None,
            };
            let (dptr, dlen) = match &dest {
                Some(d) if !d.is_empty() => (d.as_ptr(), d.len() as u32),
                _ => (std::ptr::null(), 0),
            };
            let n = unsafe { sendto(fd, data.as_ptr(), data.len(), flags, dptr, dlen) };
            Ok(if n >= 0 { res_ok(n as i64) } else { res_errno() })
        }
        "recv" | "recvfrom" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let len = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let flags = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let want_addr = args
                .get(3)
                .and_then(|s| parse_i32(s).ok())
                .unwrap_or(if op == "recvfrom" { 1 } else { 0 })
                != 0;
            let cap = len.min(MAX_IO_ALLOC);
            let mut buf = vec![0u8; cap.max(1)];
            let mut sa = [0u8; 128];
            let mut salen: u32 = 128;
            let (sa_ptr, len_ptr) = if want_addr {
                (sa.as_mut_ptr(), &mut salen as *mut u32)
            } else {
                (std::ptr::null_mut(), std::ptr::null_mut())
            };
            let n = unsafe { recvfrom(fd, buf.as_mut_ptr(), cap, flags, sa_ptr, len_ptr) };
            Ok(if n >= 0 {
                let bl = if want_addr && salen > 0 {
                    vec![sa[..(salen as usize).min(128)].to_vec()]
                } else {
                    Vec::new()
                };
                format_res(false, n as i64, &[], &buf[..n as usize], &bl)
            } else {
                res_errno()
            })
        }
        "sendmsg" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut flags = 0i32;
            let mut iov_bufs: Vec<Vec<u8>> = Vec::new();
            let mut opt_blobs: Vec<Option<Vec<u8>>> = Vec::new();
            for &tok in &args[1..] {
                if tok.starts_with("b:") {
                    iov_bufs = parse_bytes_list(tok).map_err(|_| EINVAL)?;
                } else if tok == "nil" || tok.starts_with("h:") {
                    opt_blobs.push(parse_opt_bytes(tok).map_err(|_| EINVAL)?);
                } else {
                    flags = parse_i32(tok).map_err(|_| EINVAL)?;
                }
            }
            let (mut msg_name, mut msg_ctrl) = if iov_bufs.is_empty() && !opt_blobs.is_empty() {
                // Flat payload variant: first blob is payload, subsequent blobs are name & control.
                if let Some(Some(p)) = opt_blobs.first() {
                    iov_bufs.push(p.clone());
                }
                (
                    opt_blobs.get(1).cloned().flatten(),
                    opt_blobs.get(2).cloned().flatten(),
                )
            } else {
                (
                    opt_blobs.first().cloned().flatten(),
                    opt_blobs.get(1).cloned().flatten(),
                )
            };
            let mut iovs: Vec<IoVec> = iov_bufs
                .iter_mut()
                .map(|b| IoVec {
                    _iov_base: b.as_mut_ptr(),
                    _iov_len: b.len(),
                })
                .collect();
            let (nptr, nlen) = match &mut msg_name {
                Some(b) if !b.is_empty() => (b.as_mut_ptr(), b.len() as u32),
                _ => (std::ptr::null_mut(), 0),
            };
            let (cptr, clen) = match &mut msg_ctrl {
                Some(b) if !b.is_empty() => (b.as_mut_ptr(), b.len()),
                _ => (std::ptr::null_mut(), 0),
            };
            let hdr = MsgHdr {
                _msg_name: nptr,
                msg_namelen: nlen,
                _msg_iov: if iovs.is_empty() {
                    std::ptr::null_mut()
                } else {
                    iovs.as_mut_ptr()
                },
                _msg_iovlen: iovs.len(),
                _msg_control: cptr,
                _msg_controllen: clen,
                msg_flags: 0,
            };
            let n = unsafe { sendmsg(fd, &hdr as *const MsgHdr, flags) };
            Ok(if n >= 0 { res_ok(n as i64) } else { res_errno() })
        }
        "sendmmsg" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut flags = 0i32;
            let mut blists: Vec<Vec<Vec<u8>>> = Vec::new();
            for &tok in &args[1..] {
                if tok.starts_with("b:") {
                    blists.push(parse_bytes_list(tok).map_err(|_| EINVAL)?);
                } else {
                    flags = parse_i32(tok).map_err(|_| EINVAL)?;
                }
            }
            let mut payloads = blists.first().cloned().unwrap_or_default();
            let mut names = blists.get(1).cloned().unwrap_or_default();
            if payloads.len() > 64 {
                payloads.truncate(64);
            }
            let vlen = payloads.len();
            if vlen == 0 {
                return Ok(res_ok(0));
            }
            let mut iovs: Vec<IoVec> = payloads
                .iter_mut()
                .map(|p| IoVec {
                    _iov_base: p.as_mut_ptr(),
                    _iov_len: p.len(),
                })
                .collect();
            let mut mmsgs: Vec<MMsgHdr> = Vec::with_capacity(vlen);
            for i in 0..vlen {
                let (nptr, nlen) = match names.get_mut(i) {
                    Some(nb) if !nb.is_empty() => (nb.as_mut_ptr(), nb.len() as u32),
                    _ => (std::ptr::null_mut(), 0),
                };
                mmsgs.push(MMsgHdr {
                    msg_hdr: MsgHdr {
                        _msg_name: nptr,
                        msg_namelen: nlen,
                        _msg_iov: unsafe { iovs.as_mut_ptr().add(i) },
                        _msg_iovlen: 1,
                        _msg_control: std::ptr::null_mut(),
                        _msg_controllen: 0,
                        msg_flags: 0,
                    },
                    msg_len: 0,
                });
            }
            let cnt = unsafe { sendmmsg(fd, mmsgs.as_mut_ptr(), vlen as u32, flags) };
            Ok(if cnt >= 0 {
                let lens: Vec<i64> = mmsgs[..cnt as usize]
                    .iter()
                    .map(|m| m.msg_len as i64)
                    .collect();
                res_ok_nums(cnt as i64, &lens)
            } else {
                res_errno()
            })
        }
        "recvmsg" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let max_len = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let (want_name, flags) = if args.len() >= 4 {
                (
                    parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)? != 0,
                    parse_i32(arg_str(args, 3)?).map_err(|_| EINVAL)?,
                )
            } else {
                (true, parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?)
            };
            let cap = max_len.min(MAX_IO_ALLOC);
            let mut buf = vec![0u8; cap.max(1)];
            let mut sa = [0u8; 128];
            let mut ctrl = [0u8; 1024];
            let mut iov = IoVec {
                _iov_base: buf.as_mut_ptr(),
                _iov_len: cap,
            };
            let mut hdr = MsgHdr {
                _msg_name: if want_name {
                    sa.as_mut_ptr()
                } else {
                    std::ptr::null_mut()
                },
                msg_namelen: if want_name { sa.len() as u32 } else { 0 },
                _msg_iov: &mut iov as *mut IoVec,
                _msg_iovlen: 1,
                _msg_control: ctrl.as_mut_ptr(),
                _msg_controllen: ctrl.len(),
                msg_flags: 0,
            };
            let n = unsafe { recvmsg(fd, &mut hdr as *mut MsgHdr, flags) };
            Ok(if n >= 0 {
                let peer = if want_name && hdr.msg_namelen > 0 {
                    vec![sa[..(hdr.msg_namelen as usize).min(128)].to_vec()]
                } else {
                    Vec::new()
                };
                format_res(
                    false,
                    n as i64,
                    &[hdr.msg_flags as i64],
                    &buf[..n as usize],
                    &peer,
                )
            } else {
                res_errno()
            })
        }
        "recvmmsg" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let a1 = arg_str(args, 1)?;
            let (caps, flags, tmo_tok) = if a1.starts_with("i:") {
                let list = parse_int_list(a1).map_err(|_| EINVAL)?;
                let caps: Vec<usize> = list
                    .into_iter()
                    .take(64)
                    .map(|v| (v.max(0) as usize).min(65536))
                    .collect();
                let fl = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
                (caps, fl, args.get(3).copied())
            } else {
                let vlen = parse_usize(a1).map_err(|_| EINVAL)?.min(64);
                let per_cap = parse_usize(arg_str(args, 2)?).map_err(|_| EINVAL)?.min(65536);
                let fl = parse_i32(arg_str(args, 3)?).map_err(|_| EINVAL)?;
                (vec![per_cap; vlen], fl, args.get(4).copied())
            };
            if caps.is_empty() {
                return Ok(res_ok(0));
            }
            let mut tmo_val = TimeSpec {
                tv_sec: 0,
                tv_nsec: 0,
            };
            let tmo_ptr = match tmo_tok {
                Some(tok) => match parse_opt_bytes(tok).map_err(|_| EINVAL)? {
                    Some(b) if b.len() >= 16 => {
                        tmo_val.tv_sec = i64::from_ne_bytes(b[0..8].try_into().unwrap());
                        tmo_val.tv_nsec = i64::from_ne_bytes(b[8..16].try_into().unwrap());
                        &mut tmo_val as *mut TimeSpec
                    }
                    _ => std::ptr::null_mut(),
                },
                None => std::ptr::null_mut(),
            };
            let mut bufs: Vec<Vec<u8>> = caps.iter().map(|&c| vec![0u8; c.max(1)]).collect();
            let mut iovs: Vec<IoVec> = bufs
                .iter_mut()
                .zip(caps.iter())
                .map(|(b, &c)| IoVec {
                    _iov_base: b.as_mut_ptr(),
                    _iov_len: c,
                })
                .collect();
            let mut mmsgs: Vec<MMsgHdr> = (0..caps.len())
                .map(|i| MMsgHdr {
                    msg_hdr: MsgHdr {
                        _msg_name: std::ptr::null_mut(),
                        msg_namelen: 0,
                        _msg_iov: unsafe { iovs.as_mut_ptr().add(i) },
                        _msg_iovlen: 1,
                        _msg_control: std::ptr::null_mut(),
                        _msg_controllen: 0,
                        msg_flags: 0,
                    },
                    msg_len: 0,
                })
                .collect();
            let cnt = unsafe {
                recvmmsg(fd, mmsgs.as_mut_ptr(), mmsgs.len() as u32, flags, tmo_ptr)
            };
            Ok(if cnt >= 0 {
                let n = cnt as usize;
                let mut payloads = Vec::with_capacity(n);
                let mut mflags = Vec::with_capacity(n);
                for i in 0..n {
                    let got = (mmsgs[i].msg_len as usize).min(caps[i]);
                    payloads.push(bufs[i][..got].to_vec());
                    mflags.push(mmsgs[i].msg_hdr.msg_flags as i64);
                }
                format_res(false, cnt as i64, &mflags, &[], &payloads)
            } else {
                res_errno()
            })
        }
        "getsockopt" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let level = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let optname = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let optlen = parse_u32(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            let cap = (optlen as usize).min(4096);
            let mut buf = vec![0u8; cap.max(4)];
            let mut len = cap as u32;
            let r = unsafe {
                getsockopt(
                    fd,
                    level,
                    optname,
                    buf.as_mut_ptr(),
                    &mut len as *mut u32,
                )
            };
            Ok(if r == 0 {
                let used = (len as usize).min(buf.len());
                res_ok_bytes(0, &buf[..used])
            } else {
                res_errno()
            })
        }
        "setsockopt" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let level = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let optname = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let optval = parse_opt_bytes(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            let (vptr, vlen) = match &optval {
                Some(v) => (v.as_ptr(), v.len() as u32),
                None => (std::ptr::null(), 0),
            };
            let r = unsafe { setsockopt(fd, level, optname, vptr, vlen) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "getsockname" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut sa = [0u8; 128];
            let mut len: u32 = 128;
            let r = unsafe { getsockname(fd, sa.as_mut_ptr(), &mut len as *mut u32) };
            Ok(if r == 0 {
                res_ok_bytes(0, &sa[..(len as usize).min(128)])
            } else {
                res_errno()
            })
        }
        "getpeername" => {
            let fd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let mut sa = [0u8; 128];
            let mut len: u32 = 128;
            let r = unsafe { getpeername(fd, sa.as_mut_ptr(), &mut len as *mut u32) };
            Ok(if r == 0 {
                res_ok_bytes(0, &sa[..(len as usize).min(128)])
            } else {
                res_errno()
            })
        }
        "poll" | "ppoll" => {
            let (mut pfds, timeout_ms) = if args.len() == 1 {
                (Vec::new(), parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?)
            } else if args.len() >= 3 && args[0].starts_with("i:") && args[1].starts_with("i:") {
                let fds = parse_int_list(args[0]).map_err(|_| EINVAL)?;
                let evs = parse_int_list(args[1]).map_err(|_| EINVAL)?;
                let tmo = parse_i32(args[2]).map_err(|_| EINVAL)?;
                let p = fds
                    .iter()
                    .zip(evs.iter())
                    .map(|(&f, &e)| PollFd {
                        _fd: if fd_is_protected(f as i32, protected_fd) {
                            -1
                        } else {
                            f as i32
                        },
                        _events: e as i16,
                        revents: 0,
                    })
                    .collect();
                (p, tmo)
            } else if args[0].starts_with("i:") {
                let pairs = parse_int_list(args[0]).map_err(|_| EINVAL)?;
                let tmo = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
                let mut p = Vec::with_capacity(pairs.len() / 2);
                let mut idx = 0;
                while idx + 1 < pairs.len() {
                    let f = pairs[idx] as i32;
                    p.push(PollFd {
                        _fd: if fd_is_protected(f, protected_fd) {
                            -1
                        } else {
                            f
                        },
                        _events: pairs[idx + 1] as i16,
                        revents: 0,
                    });
                    idx += 2;
                }
                (p, tmo)
            } else {
                let tmo = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
                let pairs = parse_int_list(arg_str(args, 1)?).map_err(|_| EINVAL)?;
                let mut p = Vec::with_capacity(pairs.len() / 2);
                let mut idx = 0;
                while idx + 1 < pairs.len() {
                    let f = pairs[idx] as i32;
                    p.push(PollFd {
                        _fd: if fd_is_protected(f, protected_fd) {
                            -1
                        } else {
                            f
                        },
                        _events: pairs[idx + 1] as i16,
                        revents: 0,
                    });
                    idx += 2;
                }
                (p, tmo)
            };
            let ptr = if pfds.is_empty() {
                std::ptr::null_mut()
            } else {
                pfds.as_mut_ptr()
            };
            let r = unsafe { poll(ptr, pfds.len() as u64, timeout_ms) };
            Ok(if r >= 0 {
                let revs: Vec<i64> = pfds.iter().map(|p| p.revents as i64).collect();
                res_ok_nums(r as i64, &revs)
            } else {
                res_errno()
            })
        }
        "select" | "pselect" => {
            let nfds = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut rbuf = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let mut wbuf = parse_opt_bytes(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let mut ebuf = parse_opt_bytes(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            for opt in [&mut rbuf, &mut wbuf, &mut ebuf] {
                if let Some(ref mut v) = opt {
                    v.resize(128, 0);
                }
            }
            let mut tv = TimeVal {
                tv_sec: 0,
                tv_usec: 0,
            };
            let tv_ptr = if args.len() >= 7 {
                let has_tmo = parse_i32(args[4]).map_err(|_| EINVAL)?;
                if has_tmo != 0 {
                    tv.tv_sec = parse_i64(args[5]).map_err(|_| EINVAL)?;
                    tv.tv_usec = parse_i64(args[6]).map_err(|_| EINVAL)?;
                    &mut tv as *mut TimeVal
                } else {
                    std::ptr::null_mut()
                }
            } else {
                match args.get(4) {
                    Some(&"nil") | None => std::ptr::null_mut(),
                    Some(&tok) if tok.starts_with("h:") => {
                        let b = parse_req_bytes(tok).map_err(|_| EINVAL)?;
                        if b.len() >= 16 {
                            tv.tv_sec = i64::from_ne_bytes(b[0..8].try_into().unwrap());
                            let sub = i64::from_ne_bytes(b[8..16].try_into().unwrap());
                            tv.tv_usec = if op == "pselect" { sub / 1000 } else { sub };
                            &mut tv as *mut TimeVal
                        } else {
                            std::ptr::null_mut()
                        }
                    }
                    Some(&tok) => {
                        let us = parse_i64(tok).map_err(|_| EINVAL)?;
                        if us < 0 {
                            std::ptr::null_mut()
                        } else {
                            tv.tv_sec = us / 1_000_000;
                            tv.tv_usec = us % 1_000_000;
                            &mut tv as *mut TimeVal
                        }
                    }
                }
            };
            let rp = rbuf
                .as_mut()
                .map(|v| v.as_mut_ptr())
                .unwrap_or(std::ptr::null_mut());
            let wp = wbuf
                .as_mut()
                .map(|v| v.as_mut_ptr())
                .unwrap_or(std::ptr::null_mut());
            let ep = ebuf
                .as_mut()
                .map(|v| v.as_mut_ptr())
                .unwrap_or(std::ptr::null_mut());
            let r = unsafe { select(nfds, rp, wp, ep, tv_ptr) };
            Ok(if r >= 0 {
                format_res(
                    false,
                    r as i64,
                    &[],
                    &[],
                    &[
                        rbuf.unwrap_or_default(),
                        wbuf.unwrap_or_default(),
                        ebuf.unwrap_or_default(),
                    ],
                )
            } else {
                res_errno()
            })
        }
        "epoll_create" | "epoll_create1" => {
            let flags = if op == "epoll_create1" {
                parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?
            } else {
                0
            };
            let fd = unsafe { epoll_create1(flags) };
            Ok(if fd >= 0 { res_ok(fd as i64) } else { res_errno() })
        }
        "epoll_ctl" => {
            let epfd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let ctl_op = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let fd = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            if fd_is_protected(epfd, protected_fd) || fd_is_protected(fd, protected_fd) {
                return Err(EBADF);
            }
            let ev_opt = parse_opt_bytes(arg_str(args, 3)?).map_err(|_| EINVAL)?;
            let mut ev = EpollEvent { events: 0, data: 0 };
            let ev_ptr = match ev_opt {
                Some(b) if b.len() >= 12 => {
                    ev.events = u32::from_ne_bytes(b[0..4].try_into().unwrap());
                    ev.data = u64::from_ne_bytes(b[4..12].try_into().unwrap());
                    &mut ev as *mut EpollEvent
                }
                _ => std::ptr::null_mut(),
            };
            let r = unsafe { epoll_ctl(epfd, ctl_op, fd, ev_ptr) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "epoll_wait" | "epoll_pwait" => {
            let epfd = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            if fd_is_protected(epfd, protected_fd) {
                return Err(EBADF);
            }
            let maxev = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?.clamp(1, 1024);
            let timeout = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let mut evs = vec![EpollEvent { events: 0, data: 0 }; maxev as usize];
            let cnt = unsafe { epoll_wait(epfd, evs.as_mut_ptr(), maxev, timeout) };
            Ok(if cnt >= 0 {
                let mut out = Vec::with_capacity(cnt as usize * 12);
                for ev in &evs[..cnt as usize] {
                    let ev_bits = ev.events;
                    let ev_data = ev.data;
                    out.extend_from_slice(&ev_bits.to_ne_bytes());
                    out.extend_from_slice(&ev_data.to_ne_bytes());
                }
                res_ok_bytes(cnt as i64, &out)
            } else {
                res_errno()
            })
        }
        "getaddrinfo" => {
            let node_opt = parse_opt_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let serv_opt = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cnode = node_opt.as_deref().map(to_cstr);
            let cserv = serv_opt.as_deref().map(to_cstr);
            let mut hints = AddrInfo {
                ai_flags: 0,
                ai_family: 0,
                ai_socktype: 0,
                ai_protocol: 0,
                ai_addrlen: 0,
                ai_addr: std::ptr::null_mut(),
                ai_canonname: std::ptr::null_mut(),
                ai_next: std::ptr::null_mut(),
            };
            let hints_ptr = if args.len() >= 6 {
                hints.ai_flags = parse_i32(args[2]).map_err(|_| EINVAL)?;
                hints.ai_family = parse_i32(args[3]).map_err(|_| EINVAL)?;
                hints.ai_socktype = parse_i32(args[4]).map_err(|_| EINVAL)?;
                hints.ai_protocol = parse_i32(args[5]).map_err(|_| EINVAL)?;
                &hints as *const AddrInfo
            } else if let Some(&tok) = args.get(2) {
                if let Some(b) = parse_opt_bytes(tok).map_err(|_| EINVAL)? {
                    if b.len() >= 16 {
                        hints.ai_flags = i32::from_ne_bytes(b[0..4].try_into().unwrap());
                        hints.ai_family = i32::from_ne_bytes(b[4..8].try_into().unwrap());
                        hints.ai_socktype = i32::from_ne_bytes(b[8..12].try_into().unwrap());
                        hints.ai_protocol = i32::from_ne_bytes(b[12..16].try_into().unwrap());
                    }
                    &hints as *const AddrInfo
                } else {
                    std::ptr::null()
                }
            } else {
                std::ptr::null()
            };
            let mut res_ptr: *mut AddrInfo = std::ptr::null_mut();
            let rc = unsafe {
                getaddrinfo(
                    cnode.as_ref().map_or(std::ptr::null(), |v| v.as_ptr()),
                    cserv.as_ref().map_or(std::ptr::null(), |v| v.as_ptr()),
                    hints_ptr,
                    &mut res_ptr as *mut *mut AddrInfo,
                )
            };
            if rc != 0 {
                return Ok(format_res(true, rc as i64, &[], &[], &[]));
            }
            let mut nums = Vec::new();
            let mut blist = Vec::new();
            let mut cur = res_ptr;
            let mut count = 0usize;
            while !cur.is_null() && count < 64 {
                unsafe {
                    let node = &*cur;
                    nums.push(node.ai_flags as i64);
                    nums.push(node.ai_family as i64);
                    nums.push(node.ai_socktype as i64);
                    nums.push(node.ai_protocol as i64);
                    let sa_bs = if !node.ai_addr.is_null() && node.ai_addrlen > 0 {
                        std::slice::from_raw_parts(node.ai_addr, node.ai_addrlen as usize).to_vec()
                    } else {
                        Vec::new()
                    };
                    let canon_bs = from_cstr_ptr(node.ai_canonname);
                    blist.push(sa_bs);
                    blist.push(canon_bs);
                    cur = node.ai_next;
                }
                count += 1;
            }
            if !res_ptr.is_null() {
                unsafe { freeaddrinfo(res_ptr) };
            }
            Ok(format_res(false, 0, &nums, &[], &blist))
        }
        "getnameinfo" => {
            let sa = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let (hostlen, servlen, flags) = if args.len() >= 4 {
                (
                    parse_u32(arg_str(args, 1)?).map_err(|_| EINVAL)?.min(1025),
                    parse_u32(arg_str(args, 2)?).map_err(|_| EINVAL)?.min(256),
                    parse_i32(arg_str(args, 3)?).map_err(|_| EINVAL)?,
                )
            } else {
                (
                    1025u32,
                    256u32,
                    parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?,
                )
            };
            let mut hbuf = vec![0u8; hostlen as usize];
            let mut sbuf = vec![0u8; servlen as usize];
            let rc = unsafe {
                getnameinfo(
                    sa.as_ptr(),
                    sa.len() as u32,
                    if hostlen > 0 {
                        hbuf.as_mut_ptr()
                    } else {
                        std::ptr::null_mut()
                    },
                    hostlen,
                    if servlen > 0 {
                        sbuf.as_mut_ptr()
                    } else {
                        std::ptr::null_mut()
                    },
                    servlen,
                    flags,
                )
            };
            if rc != 0 {
                Ok(format_res(true, rc as i64, &[], &[], &[]))
            } else {
                let h = if hostlen > 0 {
                    cstr_prefix(&hbuf).to_vec()
                } else {
                    Vec::new()
                };
                let s = if servlen > 0 {
                    cstr_prefix(&sbuf).to_vec()
                } else {
                    Vec::new()
                };
                Ok(format_res(false, 0, &[], &[], &[h, s]))
            }
        }
        "getifaddrs" => {
            let mut head: *mut IfAddrs = std::ptr::null_mut();
            let rc = unsafe { getifaddrs(&mut head as *mut *mut IfAddrs) };
            if rc < 0 {
                return Ok(res_errno());
            }
            let mut nums = Vec::new();
            let mut blist = Vec::new();
            let mut cur = head;
            let mut count = 0usize;
            while !cur.is_null() && count < 64 {
                unsafe {
                    let ifa = &*cur;
                    nums.push(ifa.ifa_flags as i64);
                    blist.push(from_cstr_ptr(ifa.ifa_name));
                    blist.push(sockaddr_bytes_from_ptr(ifa.ifa_addr));
                    blist.push(sockaddr_bytes_from_ptr(ifa.ifa_netmask));
                    cur = ifa.ifa_next;
                }
                count += 1;
            }
            if !head.is_null() {
                unsafe { freeifaddrs(head) };
            }
            Ok(format_res(false, 0, &nums, &[], &blist))
        }
        "if_nametoindex" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            set_errno(0);
            let idx = unsafe { if_nametoindex(cname.as_ptr()) };
            Ok(if idx != 0 {
                res_ok(idx as i64)
            } else {
                let e = last_errno();
                res_err(if e != 0 { e } else { ENODEV })
            })
        }
        "if_indextoname" => {
            let idx = parse_u32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut buf = [0u8; 16];
            let p = unsafe { if_indextoname(idx, buf.as_mut_ptr()) };
            Ok(if !p.is_null() {
                res_ok_bytes(0, cstr_prefix(&buf))
            } else {
                res_errno()
            })
        }
        "gethostname" => {
            let mut buf = [0u8; 256];
            let r = unsafe { gethostname(buf.as_mut_ptr(), buf.len()) };
            Ok(if r == 0 {
                res_ok_bytes(0, cstr_prefix(&buf))
            } else {
                res_errno()
            })
        }
        "gethostbyname" | "gethostbyname_r" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let he = unsafe { gethostbyname(cname.as_ptr()) };
            Ok(pack_hostent(he))
        }
        "gethostbyaddr" | "gethostbyaddr_r" => {
            let addr = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let af = if args.len() >= 3 {
                parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?
            } else {
                parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?
            };
            let he = unsafe { gethostbyaddr(addr.as_ptr(), addr.len() as u32, af) };
            Ok(pack_hostent(he))
        }
        "getservbyname" | "getservbyname_r" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let proto = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let cproto = proto.as_deref().map(to_cstr);
            let se = unsafe {
                getservbyname(
                    cname.as_ptr(),
                    cproto.as_ref().map_or(std::ptr::null(), |v| v.as_ptr()),
                )
            };
            Ok(pack_servent(se))
        }
        "getservbyport" | "getservbyport_r" => {
            let port = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let proto = parse_opt_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let cproto = proto.as_deref().map(to_cstr);
            let se = unsafe {
                getservbyport(
                    port,
                    cproto.as_ref().map_or(std::ptr::null(), |v| v.as_ptr()),
                )
            };
            Ok(pack_servent(se))
        }
        "res_query" | "res_nquery" | "res_search" | "res_nsearch" => {
            let dname = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let class = parse_i32(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let ty = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let anslen = args
                .get(3)
                .and_then(|s| parse_i32(s).ok())
                .unwrap_or(4096)
                .clamp(1, 65536);
            let search = op == "res_search" || op == "res_nsearch";
            let Some(func) = resolve_res_fn(search) else {
                return Err(ENOSYS);
            };
            let cdname = to_cstr(&dname);
            let mut ans = vec![0u8; anslen as usize];
            let n = unsafe { func(cdname.as_ptr(), class, ty, ans.as_mut_ptr(), anslen) };
            Ok(if n >= 0 {
                let used = (n as usize).min(ans.len());
                res_ok_bytes(n as i64, &ans[..used])
            } else {
                res_errno()
            })
        }

        // ---- Time, env, process, user, sysinfo & random ----
        "time" => {
            let t = unsafe { time(std::ptr::null_mut()) };
            Ok(res_ok(t))
        }
        "gettimeofday" => {
            let mut tv = TimeVal {
                tv_sec: 0,
                tv_usec: 0,
            };
            let r = unsafe { gettimeofday(&mut tv as *mut TimeVal, std::ptr::null_mut()) };
            Ok(if r == 0 {
                res_ok_nums(tv.tv_sec, &[tv.tv_sec, tv.tv_usec])
            } else {
                res_errno()
            })
        }
        "clock_gettime" => {
            let clk = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut ts = TimeSpec {
                tv_sec: 0,
                tv_nsec: 0,
            };
            let r = unsafe { clock_gettime(clk, &mut ts as *mut TimeSpec) };
            Ok(if r == 0 {
                res_ok_nums(ts.tv_sec, &[ts.tv_sec, ts.tv_nsec])
            } else {
                res_errno()
            })
        }
        "nanosleep" => {
            let sec = parse_i64(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let nsec = parse_i64(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let req = TimeSpec {
                tv_sec: sec,
                tv_nsec: nsec,
            };
            let r = unsafe { nanosleep(&req as *const TimeSpec, std::ptr::null_mut()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "getenv" | "secure_getenv" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let key = std::ffi::OsStr::from_bytes(&name);
            match env::var_os(key) {
                Some(val) => Ok(res_ok_bytes(1, val.as_bytes())),
                None => Ok(format_res(true, 0, &[], &[], &[])),
            }
        }
        "setenv" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let val = parse_req_bytes(arg_str(args, 1)?).map_err(|_| EINVAL)?;
            let overwrite = parse_i32(arg_str(args, 2)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let cval = to_cstr(&val);
            let r = unsafe { setenv(cname.as_ptr(), cval.as_ptr(), overwrite) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "unsetenv" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let r = unsafe { unsetenv(cname.as_ptr()) };
            Ok(if r == 0 { res_ok(0) } else { res_errno() })
        }
        "getpid" => Ok(res_ok(unsafe { getpid() } as i64)),
        "getppid" => Ok(res_ok(unsafe { getppid() } as i64)),
        "getuid" => Ok(res_ok(unsafe { getuid() } as i64)),
        "geteuid" => Ok(res_ok(unsafe { geteuid() } as i64)),
        "getgid" => Ok(res_ok(unsafe { getgid() } as i64)),
        "getegid" => Ok(res_ok(unsafe { getegid() } as i64)),
        "getpwuid" | "getpwuid_r" => {
            let uid = parse_u32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut pwd = Passwd {
                pw_name: std::ptr::null_mut(),
                pw_passwd: std::ptr::null_mut(),
                pw_uid: 0,
                pw_gid: 0,
                pw_gecos: std::ptr::null_mut(),
                pw_dir: std::ptr::null_mut(),
                pw_shell: std::ptr::null_mut(),
            };
            let mut buf = vec![0u8; 4096];
            let mut res_ptr: *mut Passwd = std::ptr::null_mut();
            let rc = unsafe {
                getpwuid_r(
                    uid,
                    &mut pwd as *mut Passwd,
                    buf.as_mut_ptr(),
                    buf.len(),
                    &mut res_ptr as *mut *mut Passwd,
                )
            };
            Ok(if rc == 0 && !res_ptr.is_null() {
                pack_passwd(&pwd)
            } else {
                res_err(if rc != 0 { rc } else { 2 })
            })
        }
        "getpwnam" | "getpwnam_r" => {
            let name = parse_req_bytes(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let cname = to_cstr(&name);
            let mut pwd = Passwd {
                pw_name: std::ptr::null_mut(),
                pw_passwd: std::ptr::null_mut(),
                pw_uid: 0,
                pw_gid: 0,
                pw_gecos: std::ptr::null_mut(),
                pw_dir: std::ptr::null_mut(),
                pw_shell: std::ptr::null_mut(),
            };
            let mut buf = vec![0u8; 4096];
            let mut res_ptr: *mut Passwd = std::ptr::null_mut();
            let rc = unsafe {
                getpwnam_r(
                    cname.as_ptr(),
                    &mut pwd as *mut Passwd,
                    buf.as_mut_ptr(),
                    buf.len(),
                    &mut res_ptr as *mut *mut Passwd,
                )
            };
            Ok(if rc == 0 && !res_ptr.is_null() {
                pack_passwd(&pwd)
            } else {
                res_err(if rc != 0 { rc } else { 2 })
            })
        }
        "sysconf" => {
            let name = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            set_errno(0);
            let r = unsafe { sysconf(name) };
            Ok(if r == -1 && last_errno() != 0 {
                res_errno()
            } else {
                res_ok(r)
            })
        }
        "uname" => {
            let mut buf = [0u8; 390];
            let r = unsafe { uname(buf.as_mut_ptr()) };
            Ok(if r == 0 {
                res_ok_bytes(0, &buf)
            } else {
                res_errno()
            })
        }
        "getrlimit" => {
            let res = parse_i32(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            let mut rl = RLimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            let r = unsafe { getrlimit(res, &mut rl as *mut RLimit) };
            Ok(if r == 0 {
                res_ok_nums(0, &[rl.rlim_cur as i64, rl.rlim_max as i64])
            } else {
                res_errno()
            })
        }
        "getrandom" | "getentropy" | "arc4random_buf" => {
            let len = parse_usize(arg_str(args, 0)?).map_err(|_| EINVAL)?.min(65536);
            let flags = args
                .get(1)
                .map(|s| parse_u32(s).map_err(|_| EINVAL))
                .transpose()?
                .unwrap_or(0);
            let mut buf = vec![0u8; len.max(1)];
            let n = unsafe { getrandom(buf.as_mut_ptr(), len, flags) };
            Ok(if n >= 0 {
                res_ok_bytes(n as i64, &buf[..n as usize])
            } else {
                res_errno()
            })
        }
        "gettid" => {
            let tid = unsafe { syscall(SYS_GETTID) };
            Ok(if tid >= 0 { res_ok(tid) } else { res_errno() })
        }
        "syscall" => {
            let nr = parse_i64(arg_str(args, 0)?).map_err(|_| EINVAL)?;
            match nr {
                SYS_GETTID => {
                    let tid = unsafe { syscall(SYS_GETTID) };
                    Ok(if tid >= 0 { res_ok(tid) } else { res_errno() })
                }
                SYS_GETRANDOM => {
                    let len = parse_usize(arg_str(args, 1)?).map_err(|_| EINVAL)?.min(65536);
                    let flags = args
                        .get(2)
                        .map(|s| parse_u32(s).map_err(|_| EINVAL))
                        .transpose()?
                        .unwrap_or(0);
                    let mut buf = vec![0u8; len.max(1)];
                    let n = unsafe { getrandom(buf.as_mut_ptr(), len, flags) };
                    Ok(if n >= 0 {
                        res_ok_bytes(n as i64, &buf[..n as usize])
                    } else {
                        res_errno()
                    })
                }
                _ => Err(ENOSYS),
            }
        }
        _ => Err(ENOSYS),
    }
}

// ---------------------------------------------------------------------------
// Session Driver, Shim (`cproof-curl`) & One-Shot Runner (`oss-proof run-curl`)
// ---------------------------------------------------------------------------

fn format_start_line(fuel: u64, argv: &[String]) -> String {
    let mut line = format!("START {fuel} {} h:{}", 1 + argv.len(), encode_hex(b"curl"));
    for a in argv {
        line.push_str(" h:");
        line.push_str(&encode_hex(a.as_bytes()));
    }
    line.push('\n');
    line
}

/// The curl arguments of a `START` line (inverse of `format_start_line`, without `argv[0]`).
/// A token that does not decode is kept as written, so a record of the run is never lost.
pub(crate) fn parse_start_argv(line: &str) -> Vec<String> {
    line.split_whitespace()
        .skip(4)
        .map(|tok| {
            tok.strip_prefix("h:")
                .and_then(|hex| decode_hex(hex).ok())
                .map(|b| String::from_utf8_lossy(&b).into_owned())
                .unwrap_or_else(|| tok.to_string())
        })
        .collect()
}

/// Process id of the peer of a connected Unix-domain socket (`SO_PEERCRED`).
pub(crate) fn peer_pid(stream: &UnixStream) -> Option<u32> {
    const SOL_SOCKET: i32 = 1;
    const SO_PEERCRED: i32 = 17;
    // struct ucred { pid_t pid; uid_t uid; gid_t gid; }
    let mut cred = [0u8; 12];
    let mut len = cred.len() as u32;
    let rc = unsafe {
        getsockopt(
            stream.as_raw_fd(),
            SOL_SOCKET,
            SO_PEERCRED,
            cred.as_mut_ptr(),
            &mut len,
        )
    };
    if rc != 0 || len as usize != cred.len() {
        return None;
    }
    let pid = i32::from_ne_bytes([cred[0], cred[1], cred[2], cred[3]]);
    u32::try_from(pid).ok().filter(|p| *p != 0)
}

pub(crate) fn append_ub_log(
    log_path: &Path,
    status: &str,
    exit_code: i64,
    leaked_heap: u64,
    detail: &str,
    argv: &[String],
) {
    let argv_json = argv
        .iter()
        .map(|a| json_str(a))
        .collect::<Vec<_>>()
        .join(",");
    let rec = format!(
        "{{\"status\":{},\"exit_code\":{exit_code},\"leaked_heap\":{leaked_heap},\"detail\":{},\"argv\":[{argv_json}]}}\n",
        json_str(status),
        json_str(detail),
    );
    if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(log_path) {
        let _ = f.write_all(rec.as_bytes());
    }
}

fn drive_session<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    protected_fd: i32,
    argv: &[String],
    ub_log_path: Option<&Path>,
) -> ExitCode {
    let mut line = String::new();
    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => {
                eprintln!("[cproof-error] unexpected EOF from Lean worker");
                return ExitCode::from(99);
            }
            Ok(_) => {}
            Err(e) => {
                eprintln!("[cproof-error] read from Lean worker failed: {e}");
                return ExitCode::from(99);
            }
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split(' ').collect();
        match parts[0] {
            "OUT" => {
                if parts.len() >= 3 {
                    if let (Ok(fd), Ok(bytes)) = (parse_i32(parts[1]), parse_req_bytes(parts[2])) {
                        if !fd_is_protected(fd, protected_fd) {
                            let _ = write_all_fd(fd, &bytes);
                        }
                    }
                }
            }
            "REQ" => {
                let reply = if parts.len() >= 2 {
                    execute_syscall(parts[1], &parts[2..], protected_fd)
                } else {
                    res_err(EINVAL)
                };
                if let Err(e) = writer
                    .write_all(reply.as_bytes())
                    .and_then(|()| writer.write_all(b"\n"))
                    .and_then(|()| writer.flush())
                {
                    eprintln!("[cproof-error] write RES to Lean worker failed: {e}");
                    return ExitCode::from(99);
                }
            }
            "DONE" => {
                let status = parts.get(1).copied().unwrap_or("ub");
                let exit_code = parts
                    .get(2)
                    .and_then(|s| parse_i64(s).ok())
                    .unwrap_or(99);
                let leaked_heap = parts
                    .get(3)
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(0);
                let detail = parts
                    .get(4)
                    .and_then(|s| parse_req_bytes(s).ok())
                    .map(|b| String::from_utf8_lossy(&b).into_owned())
                    .unwrap_or_default();

                if let Some(lp) = ub_log_path {
                    if status == "ub" || status == "oof" || leaked_heap > 0 {
                        append_ub_log(lp, status, exit_code, leaked_heap, &detail, argv);
                    }
                }

                return match status {
                    "ok" | "exit" => ExitCode::from((exit_code & 0xFF) as u8),
                    "ub" | "oof" => {
                        eprintln!("[cproof-{status}] {detail}");
                        ExitCode::from(99)
                    }
                    other => {
                        eprintln!("[cproof-error] unknown DONE status `{other}`: {detail}");
                        ExitCode::from(99)
                    }
                };
            }
            other => {
                eprintln!("[cproof-error] unexpected wire message `{other}`");
                return ExitCode::from(99);
            }
        }
    }
}

fn dup_fd_high(raw_fd: i32, min_fd: i32) -> Result<i32, String> {
    let hi = unsafe { fcntl(raw_fd, F_DUPFD_CLOEXEC, min_fd) };
    if hi < 0 {
        return Err(format!(
            "fcntl(F_DUPFD_CLOEXEC, {min_fd}) failed with errno {}",
            last_errno()
        ));
    }
    Ok(hi)
}

/// Drop-in `curl` CLI shim (`cproof-curl` / `oss-proof curl-shim`) connecting to a persistent
/// Lean worker socket at `CPROOF_CURL_SOCK`.
pub fn run_curl_shim(argv: &[String]) -> ExitCode {
    let sock_path = match env::var("CPROOF_CURL_SOCK") {
        Ok(p) if !p.is_empty() => p,
        _ => {
            eprintln!("[cproof-curl] CPROOF_CURL_SOCK environment variable not set");
            return ExitCode::from(99);
        }
    };
    let fuel = env::var("CPROOF_CURL_FUEL")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(DEFAULT_FUEL);
    let ub_log = env::var_os("CPROOF_UB_LOG")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);

    let raw_stream = match UnixStream::connect(&sock_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("[cproof-curl] failed to connect to `{sock_path}`: {e}");
            return ExitCode::from(99);
        }
    };

    // Move the control socket fd to >= 100 and drop the original low fd so fds 3..99 stay free.
    let high_fd = match dup_fd_high(raw_stream.as_raw_fd(), 100) {
        Ok(fd) => fd,
        Err(e) => {
            eprintln!("[cproof-curl] {e}");
            return ExitCode::from(99);
        }
    };
    let high_stream = unsafe { UnixStream::from_raw_fd(high_fd) };
    drop(raw_stream);

    let start_line = format_start_line(fuel, argv);
    let mut writer: &UnixStream = &high_stream;
    if let Err(e) = writer
        .write_all(start_line.as_bytes())
        .and_then(|()| writer.flush())
    {
        eprintln!("[cproof-curl] failed to send START: {e}");
        return ExitCode::from(99);
    }
    let mut reader = BufReader::new(&high_stream);
    drive_session(&mut reader, &mut writer, high_fd, argv, ub_log.as_deref())
}

pub(crate) fn find_repo_root() -> Result<PathBuf, String> {
    let mut candidates = Vec::new();
    if let Ok(cwd) = env::current_dir() {
        candidates.push(cwd);
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(parent) = exe.parent() {
            candidates.push(parent.to_path_buf());
        }
    }
    for mut cur in candidates {
        loop {
            if cur.join("lakefile.toml").is_file() && cur.join("tools/Cargo.toml").is_file() {
                return Ok(cur);
            }
            if !cur.pop() {
                break;
            }
        }
    }
    Err("could not locate oss-proof repository root (missing lakefile.toml)".to_string())
}

#[derive(Debug, PartialEq, Eq)]
struct OneshotConfig {
    ir_path: PathBuf,
    fuel: u64,
    max_stack: Option<u64>,
    ub_log: Option<PathBuf>,
    curl_args: Vec<String>,
}

fn print_oneshot_usage() {
    eprintln!(
        "\
Usage: oss-proof run-curl --ir <path> [--fuel N] [--max-stack N] [--ub-log <file>] [--] <curl-args...>

Options:
  --ir <path>        Core-IR directory or manifest JSON for curl
  --fuel <N>         Step fuel budget (default: {DEFAULT_FUEL})
  --max-stack <N>    Max Lean call stack depth passed to cproof run-curl-worker
  --ub-log <file>    Optional JSONL path to record UB/OOF/leak traces
  -h, --help         Show this help message"
    );
}

fn parse_oneshot_args(args: &[String]) -> Result<Option<OneshotConfig>, String> {
    let mut ir_path: Option<PathBuf> = None;
    let mut fuel = DEFAULT_FUEL;
    let mut max_stack: Option<u64> = None;
    let mut ub_log: Option<PathBuf> = None;
    let mut curl_args: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let tok = args[i].as_str();
        if tok == "--" {
            curl_args.extend(args[i + 1..].iter().cloned());
            break;
        }
        if matches!(tok, "-h" | "--help") && ir_path.is_none() {
            return Ok(None);
        }
        let next_val = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for `{flag}`"))
        };
        match tok {
            "--ir" => ir_path = Some(PathBuf::from(next_val(&mut i, "--ir")?)),
            "--fuel" => {
                let v = next_val(&mut i, "--fuel")?;
                fuel = v
                    .parse()
                    .map_err(|_| format!("invalid --fuel integer `{v}`"))?;
            }
            "--max-stack" => {
                let v = next_val(&mut i, "--max-stack")?;
                max_stack = Some(
                    v.parse()
                        .map_err(|_| format!("invalid --max-stack integer `{v}`"))?,
                );
            }
            "--ub-log" => ub_log = Some(PathBuf::from(next_val(&mut i, "--ub-log")?)),
            _ => {
                curl_args.extend(args[i..].iter().cloned());
                break;
            }
        }
        i += 1;
    }

    let ir = ir_path.ok_or_else(|| {
        "missing required `--ir <path>` (try `oss-proof run-curl --help`)".to_string()
    })?;
    Ok(Some(OneshotConfig {
        ir_path: ir,
        fuel,
        max_stack,
        ub_log,
        curl_args,
    }))
}

/// One-shot Lean curl runner (`oss-proof run-curl --ir <path> [--fuel N] [--max-stack N] [--] <curl-args...>`).
pub fn run_oneshot_from_args(args: &[String]) -> ExitCode {
    let cfg = match parse_oneshot_args(args) {
        Ok(Some(c)) => c,
        Ok(None) => {
            print_oneshot_usage();
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    let root = match find_repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let cproof = root.join(".lake/build/bin/cproof");
    if !cproof.is_file() {
        eprintln!(
            "[run-curl] missing {}. Build first via `lake build cproof`.",
            cproof.display()
        );
        return ExitCode::FAILURE;
    }

    let mut cmd = Command::new(&cproof);
    cmd.arg("run-curl-worker").arg("--ir").arg(&cfg.ir_path);
    if let Some(ms) = cfg.max_stack {
        cmd.arg("--max-stack").arg(ms.to_string());
    }
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("[run-curl] failed to spawn `{}`: {e}", cproof.display());
            return ExitCode::FAILURE;
        }
    };

    let raw_in = child.stdin.take().unwrap();
    let raw_out = child.stdout.take().unwrap();

    // Relocate worker pipe fds to >= 100 so emulated curl gets clean fds starting at 3.
    let hi_in = match dup_fd_high(raw_in.as_raw_fd(), 100) {
        Ok(fd) => fd,
        Err(e) => {
            eprintln!("[run-curl] {e}");
            let _ = child.kill();
            let _ = child.wait();
            return ExitCode::FAILURE;
        }
    };
    drop(raw_in);
    let mut worker_in = unsafe { File::from_raw_fd(hi_in) };

    let hi_out = match dup_fd_high(raw_out.as_raw_fd(), 101) {
        Ok(fd) => fd,
        Err(e) => {
            eprintln!("[run-curl] {e}");
            let _ = child.kill();
            let _ = child.wait();
            return ExitCode::FAILURE;
        }
    };
    drop(raw_out);
    let worker_out_file = unsafe { File::from_raw_fd(hi_out) };
    let mut worker_out = BufReader::new(worker_out_file);

    // Wait for READY banner from worker.
    let mut ready_line = String::new();
    match worker_out.read_line(&mut ready_line) {
        Ok(n) if n > 0 && ready_line.trim() == "READY" => {}
        Ok(_) => {
            eprintln!(
                "[run-curl] expected `READY` from worker, got `{}`",
                ready_line.trim()
            );
            let _ = child.kill();
            let _ = child.wait();
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("[run-curl] failed waiting for worker READY: {e}");
            let _ = child.kill();
            let _ = child.wait();
            return ExitCode::FAILURE;
        }
    }

    let start_line = format_start_line(cfg.fuel, &cfg.curl_args);
    if let Err(e) = worker_in
        .write_all(start_line.as_bytes())
        .and_then(|()| worker_in.flush())
    {
        eprintln!("[run-curl] failed to send START: {e}");
        let _ = child.kill();
        let _ = child.wait();
        return ExitCode::FAILURE;
    }

    let rc = drive_session(
        &mut worker_out,
        &mut worker_in,
        hi_in,
        &cfg.curl_args,
        cfg.ub_log.as_deref(),
    );

    let _ = worker_in.write_all(b"QUIT\n");
    let _ = worker_in.flush();
    drop(worker_in);
    drop(worker_out);
    let _ = child.wait();
    rc
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    use std::mem::size_of;

    fn s(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn test_abi_struct_sizes_x86_64() {
        assert_eq!(size_of::<PollFd>(), 8);
        assert_eq!(size_of::<EpollEvent>(), 12);
        assert_eq!(size_of::<AddrInfo>(), 48);
        assert_eq!(size_of::<IfAddrs>(), 56);
        assert_eq!(size_of::<Passwd>(), 48);
        assert_eq!(size_of::<GlobT>(), 72);
        assert_eq!(size_of::<IoVec>(), 16);
        assert_eq!(size_of::<MsgHdr>(), 56);
        assert_eq!(size_of::<MMsgHdr>(), 64);
        assert_eq!(size_of::<RLimit>(), 16);
        assert_eq!(size_of::<TimeVal>(), 16);
        assert_eq!(size_of::<TimeSpec>(), 16);
        assert_eq!(size_of::<HostEnt>(), 32);
        assert_eq!(size_of::<ServEnt>(), 32);
    }

    #[test]
    fn test_hex_and_wire_codecs() {
        assert_eq!(encode_hex(b""), "");
        assert_eq!(encode_hex(b"abc\x00\xff"), "61626300ff");
        assert_eq!(decode_hex("").unwrap(), b"");
        assert_eq!(decode_hex("61626300FF").unwrap(), b"abc\x00\xff");
        assert!(decode_hex("abc").is_err());
        assert!(decode_hex("zz").is_err());

        assert_eq!(parse_opt_bytes("nil").unwrap(), None);
        assert_eq!(parse_opt_bytes("h:").unwrap(), Some(vec![]));
        assert_eq!(parse_opt_bytes("h:6869").unwrap(), Some(b"hi".to_vec()));
        assert!(parse_opt_bytes("bad").is_err());

        assert_eq!(parse_int_list("i:0").unwrap(), Vec::<i64>::new());
        assert_eq!(parse_int_list("i:3:1,-2,42").unwrap(), vec![1, -2, 42]);
        assert!(parse_int_list("i:2:1").is_err());

        assert_eq!(parse_bytes_list("b:0").unwrap(), Vec::<Vec<u8>>::new());
        assert_eq!(parse_bytes_list("b:1:").unwrap(), vec![Vec::<u8>::new()]);
        assert_eq!(
            parse_bytes_list("b:2:61:").unwrap(),
            vec![b"a".to_vec(), Vec::<u8>::new()]
        );
        assert_eq!(
            parse_bytes_list("b:2:61:6263").unwrap(),
            vec![b"a".to_vec(), b"bc".to_vec()]
        );

        assert_eq!(format_res(false, 0, &[], &[], &[]), "RES 0 0 i:0 h: b:0");
        assert_eq!(
            format_res(true, -1, &[2], b"", &[vec![]]),
            "RES 1 -1 i:1:2 h: b:1:"
        );
        assert_eq!(
            format_res(false, 7, &[10, 20], b"hi", &[b"a".to_vec(), vec![]]),
            "RES 0 7 i:2:10,20 h:6869 b:2:61:"
        );
    }

    #[test]
    fn test_parse_fopen_mode() {
        assert_eq!(parse_fopen_mode(b"r"), Ok(O_RDONLY));
        assert_eq!(parse_fopen_mode(b"rb+"), Ok(O_RDWR));
        assert_eq!(parse_fopen_mode(b"w"), Ok(O_WRONLY | O_CREAT | O_TRUNC));
        assert_eq!(
            parse_fopen_mode(b"w+xe"),
            Ok(O_RDWR | O_CREAT | O_TRUNC | O_EXCL | O_CLOEXEC)
        );
        assert_eq!(parse_fopen_mode(b"a"), Ok(O_WRONLY | O_CREAT | O_APPEND));
        assert_eq!(parse_fopen_mode(b"a+"), Ok(O_RDWR | O_CREAT | O_APPEND));
        assert!(parse_fopen_mode(b"z").is_err());
    }

    #[test]
    fn test_execute_syscall_basic_ops() {
        // getpid / getuid / time / uname / getcwd / getrandom
        let r_pid = execute_syscall("getpid", &[], -1);
        assert!(r_pid.starts_with("RES 0 "));
        let pid_tok: i64 = r_pid.split(' ').nth(2).unwrap().parse().unwrap();
        assert!(pid_tok > 0);

        let r_uname = execute_syscall("uname", &[], -1);
        let uname_hex = r_uname.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert_eq!(decode_hex(uname_hex).unwrap().len(), 390);

        let r_cwd = execute_syscall("getcwd", &[], -1);
        assert!(r_cwd.starts_with("RES 0 0 "));
        let cwd_hex = r_cwd.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert!(!decode_hex(cwd_hex).unwrap().is_empty());

        let r_rand = execute_syscall("getrandom", &["16", "0"], -1);
        let rand_hex = r_rand.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert_eq!(decode_hex(rand_hex).unwrap().len(), 16);

        // getenv on PATH vs nonexistent
        let path_arg = format!("h:{}", encode_hex(b"PATH"));
        let r_env = execute_syscall("getenv", &[&path_arg], -1);
        assert!(r_env.starts_with("RES 0 1 "));

        let missing_arg = format!("h:{}", encode_hex(b"CPROOF_DEFINITELY_UNSET_VAR_XYZ"));
        let r_miss = execute_syscall("getenv", &[&missing_arg], -1);
        assert_eq!(r_miss, "RES 1 0 i:0 h: b:0");

        // protected_fd guard on close
        let r_prot = execute_syscall("close", &["105"], 105);
        assert_eq!(r_prot, format!("RES 1 -1 i:1:{EBADF} h: b:0"));
    }

    #[test]
    fn test_execute_syscall_pipe_write_read_delim_and_close() {
        let r_pipe = execute_syscall("pipe", &[], -1);
        let parts: Vec<&str> = r_pipe.split(' ').collect();
        assert_eq!(parts[1], "0");
        let fds = parse_int_list(parts[3]).unwrap();
        assert_eq!(fds.len(), 2);
        let rfd = fds[0].to_string();
        let wfd = fds[1].to_string();

        let payload = format!("h:{}", encode_hex(b"hello\nworld\n"));
        let r_wr = execute_syscall("write", &[&wfd, &payload], -1);
        assert_eq!(r_wr, "RES 0 12 i:0 h: b:0");

        let r_line1 = execute_syscall("read_delim", &[&rfd, "64", "10"], -1);
        let h1 = r_line1.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert_eq!(decode_hex(h1).unwrap(), b"hello\n");

        let r_line2 = execute_syscall("read_delim", &[&rfd, "64", "10"], -1);
        let h2 = r_line2.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert_eq!(decode_hex(h2).unwrap(), b"world\n");

        assert_eq!(execute_syscall("close", &[&rfd], -1), "RES 0 0 i:0 h: b:0");
        assert_eq!(execute_syscall("close", &[&wfd], -1), "RES 0 0 i:0 h: b:0");
    }

    #[test]
    fn test_execute_syscall_socketpair_select_and_getnameinfo() {
        let r_sp = execute_syscall("socketpair", &["1", "1", "0"], -1);
        let parts: Vec<&str> = r_sp.split(' ').collect();
        assert_eq!(parts[1], "0");
        let fds = parse_int_list(parts[3]).unwrap();
        assert_eq!(fds.len(), 2);
        let s0 = fds[0].to_string();
        let s1 = fds[1].to_string();

        let msg = format!("h:{}", encode_hex(b"ping"));
        let r_snd = execute_syscall("sendto", &[&s0, &msg, "0", "nil"], -1);
        assert_eq!(r_snd, "RES 0 4 i:0 h: b:0");

        // 7-arg select wire format emitted by IoOracle.lean
        let r_sel = execute_syscall("select", &["0", "nil", "nil", "nil", "1", "0", "0"], -1);
        assert_eq!(r_sel, "RES 0 0 i:0 h: b:3:::");

        // 4-arg recvmsg wire format emitted by IoOracle.lean
        let r_rcv = execute_syscall("recvmsg", &[&s1, "64", "0", "0"], -1);
        let rparts: Vec<&str> = r_rcv.split(' ').collect();
        assert_eq!(rparts[1], "0");
        assert_eq!(rparts[2], "4");
        assert_eq!(
            decode_hex(rparts[4].strip_prefix("h:").unwrap()).unwrap(),
            b"ping"
        );

        // 2-arg getnameinfo wire format emitted by IoOracle.lean (127.0.0.1:80, NI_NUMERICHOST|NI_NUMERICSERV = 3)
        let mut sa_in = [0u8; 16];
        sa_in[0..2].copy_from_slice(&AF_INET.to_ne_bytes());
        sa_in[2..4].copy_from_slice(&80u16.to_be_bytes());
        sa_in[4..8].copy_from_slice(&[127, 0, 0, 1]);
        let sa_tok = format!("h:{}", encode_hex(&sa_in));
        let r_ni = execute_syscall("getnameinfo", &[&sa_tok, "3"], -1);
        let niparts: Vec<&str> = r_ni.split(' ').collect();
        assert_eq!(niparts[1], "0");
        let bl = parse_bytes_list(niparts[5]).unwrap();
        assert_eq!(bl, vec![b"127.0.0.1".to_vec(), b"80".to_vec()]);

        assert_eq!(execute_syscall("close", &[&s0], -1), "RES 0 0 i:0 h: b:0");
        assert_eq!(execute_syscall("close", &[&s1], -1), "RES 0 0 i:0 h: b:0");
    }

    #[test]
    fn test_execute_syscall_tmpfile_and_fstat() {
        let r_tmp = execute_syscall("tmpfile", &[], -1);
        let parts: Vec<&str> = r_tmp.split(' ').collect();
        assert_eq!(parts[1], "0");
        let fd_str = parts[2];

        let r_st = execute_syscall("fstat", &[fd_str], -1);
        let st_hex = r_st.split(' ').nth(4).unwrap().strip_prefix("h:").unwrap();
        assert_eq!(decode_hex(st_hex).unwrap().len(), 144);

        assert_eq!(execute_syscall("close", &[fd_str], -1), "RES 0 0 i:0 h: b:0");
    }

    #[test]
    fn test_drive_session_protocol() {
        let script = format!(
            "REQ getpid\nDONE ok 42 0 h:{}\n",
            encode_hex(b"completed")
        );
        let mut reader = Cursor::new(script.as_bytes());
        let mut out = Vec::<u8>::new();
        let rc = drive_session(&mut reader, &mut out, 100, &s(&["--version"]), None);
        assert_eq!(rc, ExitCode::from(42));
        let sent = String::from_utf8(out).unwrap();
        assert!(sent.starts_with("RES 0 "));
        assert!(sent.ends_with('\n'));

        let ub_script = format!("DONE ub 0 3 h:{}\n", encode_hex(b"oob read"));
        let mut reader2 = Cursor::new(ub_script.as_bytes());
        let mut out2 = Vec::<u8>::new();
        let rc2 = drive_session(&mut reader2, &mut out2, 100, &s(&["-s"]), None);
        assert_eq!(rc2, ExitCode::from(99));
    }

    #[test]
    fn test_parse_oneshot_args() {
        assert_eq!(parse_oneshot_args(&s(&["--help"])).unwrap(), None);
        let cfg = parse_oneshot_args(&s(&[
            "--ir",
            "build/curl-full-ir",
            "--fuel",
            "12345",
            "--max-stack",
            "512",
            "--",
            "--version",
            "-s",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(cfg.ir_path, PathBuf::from("build/curl-full-ir"));
        assert_eq!(cfg.fuel, 12345);
        assert_eq!(cfg.max_stack, Some(512));
        assert_eq!(cfg.curl_args, s(&["--version", "-s"]));
        assert!(parse_oneshot_args(&s(&["--version"])).is_err());
    }
}

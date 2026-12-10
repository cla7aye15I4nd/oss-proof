//! Native curl differential test runner (`oss-proof diff-curl`).
//!
//! Runs curl's own `runtests.pl` test suite using a persistent Lean `Core.IR` worker
//! (`cproof run-curl-worker`) behind a single-thread Unix domain socket relay and the
//! `cproof-curl` symlink shim (`tools/src/os_bridge.rs`).

use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::Shutdown;
use std::os::unix::fs::symlink;
use std::os::unix::net::{UnixListener, UnixStream};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};

use crate::c2lean::json::parse_str;
use crate::os_bridge::{append_ub_log, find_repo_root, json_str, parse_start_argv, peer_pid};
use crate::watchdog::{kill_tree, NO_PROCESS_GROUP};

const DEFAULT_FUEL: u64 = 50_000_000;
const DEFAULT_MAX_STACK: u64 = 256;
const DEFAULT_TIMEOUT_SECS: u64 = 30;

#[derive(Debug, Clone, PartialEq, Eq)]
struct DiffCurlArgs {
    ir: Option<PathBuf>,
    module: Option<String>,
    libs: Vec<String>,
    curl_tests: Option<PathBuf>,
    ref_curl: Option<PathBuf>,
    tests: Option<String>,
    shard: Option<(usize, usize)>,
    exclude: Vec<u32>,
    fuel: u64,
    max_stack: u64,
    timeout: u64,
    wall_secs: Option<u64>,
    out_dir: PathBuf,
    verbose: bool,
}

impl DiffCurlArgs {
    /// Wall-clock limit of one model invocation; `None` when switched off with `--wall-secs 0`.
    /// Without the option it follows `--timeout`, so that curl's own `--max-time` fires first.
    fn wall_limit(&self) -> Option<Duration> {
        let secs = self
            .wall_secs
            .unwrap_or_else(|| self.timeout.saturating_mul(2).saturating_add(60));
        (secs > 0).then(|| Duration::from_secs(secs))
    }
}

impl Default for DiffCurlArgs {
    fn default() -> Self {
        Self {
            ir: None,
            module: None,
            libs: Vec::new(),
            curl_tests: None,
            ref_curl: None,
            tests: None,
            shard: None,
            exclude: Vec::new(),
            fuel: DEFAULT_FUEL,
            max_stack: DEFAULT_MAX_STACK,
            timeout: DEFAULT_TIMEOUT_SECS,
            wall_secs: None,
            out_dir: PathBuf::from("build/curl-diff"),
            verbose: false,
        }
    }
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof diff-curl [OPTIONS]

Run curl's native test suite (`runtests.pl`) against a persistent Lean Core-IR worker.

Options:
  --module <Lean.Mod>     Compiled Lean .olean module to execute (default: Curl.Code.All when built)
  --lib <Lean.Mod>        Library archive linked on demand before `Musl.All` (repeatable, in link
                          order): `Mbedtls.All`, `Zlib.All`, `Libpsl.All` for curl-core; `Musl.Glibc`
                          for a program translated against glibc headers
  --ir <dir_or_manifest>  Core-IR JSON directory/manifest override (fallback if --module unset)
  --curl-tests <dir>      Curl tests directory (default: build/curl-full/tests or build/upstream-latest/curl/tests)
  --ref-curl <bin>        Reference curl binary for `-vc` (default: build/curl-full/src/curl or build/optA-noasm/obj/curl/src/curl)
  --tests <spec>          Test spec passed to runtests.pl (e.g. \"1 to 50\" or \"1 2 3\")
  --shard <i/N>           1-indexed shard over sorted numeric test<num> files in tests/data
  --exclude <nums>        Test numbers left out of the run (\"20 61 73\"): removed from the shard,
                          or passed to runtests.pl as `!<num>` after --tests
  --fuel <N>              Step fuel per curl invocation (default: {DEFAULT_FUEL})
  --max-stack <N>         Max Lean call stack depth (default: {DEFAULT_MAX_STACK})
  --timeout <secs>        Per-test timeout passed to runtests.pl -m=<secs> (default: {DEFAULT_TIMEOUT_SECS}); runtests.pl
                          hands it to curl as `--max-time`, so the model itself has to notice it
  --wall-secs <secs>      Wall-clock limit of one model invocation, enforced by this process: on
                          expiry the shim and the worker are killed, the worker is started again
                          and the invocation is recorded as `timeout` (default: 2 * timeout + 60;
                          0 = no limit)
  --out-dir <dir>         Output directory for socket, shim, UB log & summary (default: build/curl-diff)
  --verbose               Stream runtests.pl output live
  -h, --help              Show this help message"
    );
}

fn parse_shard(spec: &str) -> Result<(usize, usize), String> {
    let (lhs, rhs) = spec
        .split_once('/')
        .ok_or_else(|| format!("invalid --shard `{spec}` (expected i/N)"))?;
    let idx: usize = lhs
        .parse()
        .map_err(|_| format!("invalid shard index `{lhs}` in `{spec}`"))?;
    let total: usize = rhs
        .parse()
        .map_err(|_| format!("invalid shard total `{rhs}` in `{spec}`"))?;
    if total == 0 || idx == 0 || idx > total {
        return Err(format!(
            "invalid --shard `{spec}`: require 1 <= i <= N and N >= 1"
        ));
    }
    Ok((idx, total))
}

fn parse_args(raw: &[String]) -> Result<Option<DiffCurlArgs>, String> {
    let mut cfg = DiffCurlArgs::default();
    let mut i = 0;
    while i < raw.len() {
        let a = raw[i].as_str();
        if matches!(a, "-h" | "--help") {
            return Ok(None);
        }
        if a == "--verbose" {
            cfg.verbose = true;
            i += 1;
            continue;
        }
        let (flag, inline_val) = match a.split_once('=') {
            Some((f, v)) => (f, Some(v)),
            None => (a, None),
        };
        let next_val = |idx: &mut usize| -> Result<String, String> {
            if let Some(v) = inline_val {
                Ok(v.to_string())
            } else if *idx + 1 < raw.len() {
                *idx += 1;
                Ok(raw[*idx].clone())
            } else {
                Err(format!("missing value for `{flag}`"))
            }
        };
        match flag {
            "--module" => cfg.module = Some(next_val(&mut i)?),
            "--lib" => cfg.libs.push(next_val(&mut i)?),
            "--ir" => cfg.ir = Some(PathBuf::from(next_val(&mut i)?)),
            "--curl-tests" => cfg.curl_tests = Some(PathBuf::from(next_val(&mut i)?)),
            "--ref-curl" => cfg.ref_curl = Some(PathBuf::from(next_val(&mut i)?)),
            "--tests" => cfg.tests = Some(next_val(&mut i)?),
            "--shard" => cfg.shard = Some(parse_shard(&next_val(&mut i)?)?),
            "--exclude" => {
                for tok in next_val(&mut i)?.split_whitespace() {
                    let n = tok
                        .parse::<u32>()
                        .map_err(|_| format!("invalid test number `{tok}` in --exclude"))?;
                    cfg.exclude.push(n);
                }
            }
            "--fuel" => {
                let v = next_val(&mut i)?;
                cfg.fuel = v
                    .parse()
                    .map_err(|_| format!("invalid --fuel integer `{v}`"))?;
            }
            "--max-stack" => {
                let v = next_val(&mut i)?;
                cfg.max_stack = v
                    .parse()
                    .map_err(|_| format!("invalid --max-stack integer `{v}`"))?;
            }
            "--timeout" => {
                let v = next_val(&mut i)?;
                cfg.timeout = v
                    .parse()
                    .map_err(|_| format!("invalid --timeout integer `{v}`"))?;
            }
            "--wall-secs" => {
                let v = next_val(&mut i)?;
                cfg.wall_secs = Some(
                    v.parse()
                        .map_err(|_| format!("invalid --wall-secs integer `{v}`"))?,
                );
            }
            "--out-dir" => cfg.out_dir = PathBuf::from(next_val(&mut i)?),
            other => return Err(format!("unrecognized option `{other}`")),
        }
        i += 1;
    }
    if cfg.tests.is_some() && cfg.shard.is_some() {
        return Err("cannot specify both `--tests` and `--shard`".to_string());
    }
    Ok(Some(cfg))
}

fn resolve_abs(base: &Path, p: &Path) -> PathBuf {
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        base.join(p)
    };
    joined.canonicalize().unwrap_or(joined)
}

fn pick_default_path(root: &Path, primary: &str, fallback: &str) -> PathBuf {
    let p1 = root.join(primary);
    if p1.exists() {
        p1
    } else {
        root.join(fallback)
    }
}

fn find_runtests_pl(root: &Path, curl_tests_dir: &Path) -> Result<PathBuf, String> {
    let candidates = [
        curl_tests_dir.join("runtests.pl"),
        root.join("build/upstream/curl/tests/runtests.pl"),
        root.join("build/upstream-latest/curl/tests/runtests.pl"),
    ];
    for c in &candidates {
        if c.is_file() {
            return Ok(c.canonicalize().unwrap_or_else(|_| c.clone()));
        }
    }
    Err(format!(
        "could not locate runtests.pl in {}, build/upstream/curl/tests, or build/upstream-latest/curl/tests",
        curl_tests_dir.display()
    ))
}

fn find_data_dir(root: &Path, curl_tests_dir: &Path, runtests_pl: &Path) -> Result<PathBuf, String> {
    let mut candidates = vec![curl_tests_dir.join("data")];
    if let Some(parent) = runtests_pl.parent() {
        candidates.push(parent.join("data"));
    }
    candidates.push(root.join("build/upstream-latest/curl/tests/data"));
    for c in &candidates {
        if c.is_dir() {
            return Ok(c.clone());
        }
    }
    Err(format!(
        "could not locate curl test data directory under {} or build/upstream-latest/curl/tests/data",
        curl_tests_dir.display()
    ))
}

fn discover_numeric_tests(data_dir: &Path) -> Result<Vec<u32>, String> {
    let entries = fs::read_dir(data_dir)
        .map_err(|e| format!("failed to read {}: {e}", data_dir.display()))?;
    let mut nums = Vec::new();
    for ent in entries.flatten() {
        let fname = ent.file_name();
        let Some(s) = fname.to_str() else {
            continue;
        };
        if let Some(rest) = s.strip_prefix("test") {
            if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                if let Ok(n) = rest.parse::<u32>() {
                    nums.push(n);
                }
            }
        }
    }
    nums.sort_unstable();
    nums.dedup();
    Ok(nums)
}

fn compute_shard(tests: &[u32], shard_idx: usize, shard_total: usize) -> Vec<u32> {
    let n = tests.len();
    let start = (shard_idx - 1) * n / shard_total;
    let end = shard_idx * n / shard_total;
    tests[start..end].to_vec()
}

/// Relay one client session (`START -> [OUT | REQ/RES]* -> DONE`) between a `UnixStream`
/// and the persistent Lean worker pipes. Returns `false` if the Lean worker itself broke.
/// `start_line` receives the client's `START` line (it stays empty for a spurious connection).
fn relay_one_session<R: BufRead, W: Write>(
    stream: UnixStream,
    worker_in: &mut W,
    worker_out: &mut R,
    start_line: &mut String,
) -> bool {
    let mut client_reader = BufReader::new(&stream);
    let mut client_writer: &UnixStream = &stream;

    start_line.clear();
    match client_reader.read_line(start_line) {
        Ok(0) | Err(_) => return true, // Spurious or wakeup connection; keep worker alive.
        Ok(_) => {}
    }
    if start_line.trim().is_empty() {
        return true;
    }

    if worker_in
        .write_all(start_line.as_bytes())
        .and_then(|()| worker_in.flush())
        .is_err()
    {
        return false;
    }

    let mut client_dead = false;
    let mut worker_line = String::new();
    let mut client_reply = String::new();
    loop {
        worker_line.clear();
        match worker_out.read_line(&mut worker_line) {
            Ok(0) | Err(_) => return false,
            Ok(_) => {}
        }

        if !client_dead
            && client_writer
                .write_all(worker_line.as_bytes())
                .and_then(|()| client_writer.flush())
                .is_err()
        {
            client_dead = true;
        }

        if worker_line.starts_with("REQ ") {
            if client_dead {
                // Client was killed (e.g. test timeout); fail syscall with EINTR so worker finishes cleanly.
                if worker_in
                    .write_all(b"RES 1 -1 i:1:4 h: b:0\n")
                    .and_then(|()| worker_in.flush())
                    .is_err()
                {
                    return false;
                }
            } else {
                client_reply.clear();
                match client_reader.read_line(&mut client_reply) {
                    Ok(n) if n > 0 => {
                        if worker_in
                            .write_all(client_reply.as_bytes())
                            .and_then(|()| worker_in.flush())
                            .is_err()
                        {
                            return false;
                        }
                    }
                    _ => {
                        client_dead = true;
                        if worker_in
                            .write_all(b"RES 1 -1 i:1:4 h: b:0\n")
                            .and_then(|()| worker_in.flush())
                            .is_err()
                        {
                            return false;
                        }
                    }
                }
            }
        } else if worker_line.starts_with("DONE ") {
            return true;
        }
    }
}

/// How to start `cproof run-curl-worker`; kept so that a killed worker can be started again.
struct WorkerSpec {
    program: PathBuf,
    args: Vec<String>,
    envs: Vec<(String, String)>,
}

/// A running worker that has announced `READY`, in a process group of its own.
struct Worker {
    child: Child,
    stdin: ChildStdin,
    out: BufReader<ChildStdout>,
}

impl WorkerSpec {
    fn spawn(&self) -> Result<Worker, String> {
        let mut child = Command::new(&self.program)
            .args(&self.args)
            .envs(self.envs.iter().map(|(k, v)| (k, v)))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .process_group(0)
            .spawn()
            .map_err(|e| format!("failed to spawn worker `{}`: {e}", self.program.display()))?;
        let stdin = child.stdin.take().unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let mut ready_line = String::new();
        match out.read_line(&mut ready_line) {
            Ok(n) if n > 0 && ready_line.trim() == "READY" => Ok(Worker { child, stdin, out }),
            Ok(n) => {
                if n > 0 {
                    kill_tree(child.id(), child.id() as i32);
                }
                let status = child.wait().ok();
                Err(format!(
                    "worker exited before READY (got `{}`; status={status:?})",
                    ready_line.trim()
                ))
            }
            Err(e) => {
                kill_tree(child.id(), child.id() as i32);
                let _ = child.wait();
                Err(format!("error waiting for worker READY: {e}"))
            }
        }
    }
}

impl Worker {
    /// Ask an idle worker to stop, and reap it.
    fn quit(mut self) {
        let _ = self.stdin.write_all(b"QUIT\n");
        let _ = self.stdin.flush();
        drop(self.stdin);
        let _ = self.child.wait();
    }

    /// Kill the worker's process group, and reap it.
    fn kill(mut self) {
        kill_tree(self.child.id(), self.child.id() as i32);
        let _ = self.child.wait();
    }
}

/// What the wall-clock guard kills when the session it watches runs past its deadline.
struct Armed {
    deadline: Instant,
    worker_pid: u32,
    /// The shim process `runtests.pl` is waiting for. It may sit in a host system call made on
    /// behalf of the model (`poll` without a timeout), so nothing short of a signal ends it.
    client_pid: Option<u32>,
    /// The shim's connection: shut down so that the relay never waits for a reply from it.
    client: Option<UnixStream>,
}

#[derive(Default)]
struct GuardState {
    armed: Option<Armed>,
    fired: bool,
    stop: bool,
}

/// Wall-clock limit of one model invocation, enforced from outside the worker: the relay arms it
/// when a session starts and disarms it when the session ends; a thread running `watch` kills
/// the worker and the shim of a session that is still armed at its deadline.
#[derive(Default)]
struct SessionGuard {
    state: Mutex<GuardState>,
    wake: Condvar,
}

impl SessionGuard {
    fn lock(&self) -> MutexGuard<'_, GuardState> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn arm(&self, armed: Armed) {
        let mut st = self.lock();
        st.armed = Some(armed);
        st.fired = false;
        self.wake.notify_all();
    }

    /// End the watch on the current session. Returns whether the deadline struck first.
    fn disarm(&self) -> bool {
        let mut st = self.lock();
        st.armed = None;
        std::mem::take(&mut st.fired)
    }

    fn stop(&self) {
        self.lock().stop = true;
        self.wake.notify_all();
    }

    /// Body of the guard thread; returns after `stop`.
    fn watch(&self) {
        let mut st = self.lock();
        while !st.stop {
            let now = Instant::now();
            st = match st.armed.as_ref().map(|a| a.deadline) {
                None => self.wake.wait(st).unwrap_or_else(|e| e.into_inner()),
                Some(deadline) if now < deadline => self
                    .wake
                    .wait_timeout(st, deadline - now)
                    .map(|(g, _)| g)
                    .unwrap_or_else(|e| e.into_inner().0),
                Some(_) => {
                    // The lock is held across the kill: `disarm` cannot return "in time" for a
                    // session whose worker is being killed.
                    if let Some(armed) = st.armed.take() {
                        if let Some(pid) = armed.client_pid {
                            kill_tree(pid, NO_PROCESS_GROUP);
                        }
                        if let Some(client) = &armed.client {
                            let _ = client.shutdown(Shutdown::Both);
                        }
                        kill_tree(armed.worker_pid, armed.worker_pid as i32);
                        st.fired = true;
                    }
                    st
                }
            };
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum SessionEnd {
    /// The worker answered `DONE` (or the connection carried no `START`).
    Done,
    /// The worker's pipes broke for a reason other than the wall-clock limit.
    WorkerLost,
    /// The wall-clock limit struck: worker and shim were killed.
    Timeout,
}

/// One relayed session under the wall-clock limit. `client_pid` is the process to kill with the
/// worker on expiry. Returns how the session ended and its `START` line.
fn run_guarded_session(
    stream: UnixStream,
    worker: &mut Worker,
    guard: &SessionGuard,
    limit: Option<Duration>,
    client_pid: Option<u32>,
) -> (SessionEnd, String) {
    if let Some(limit) = limit {
        guard.arm(Armed {
            deadline: Instant::now() + limit,
            worker_pid: worker.child.id(),
            client_pid,
            client: stream.try_clone().ok(),
        });
    }
    let mut start_line = String::new();
    let worker_ok = relay_one_session(stream, &mut worker.stdin, &mut worker.out, &mut start_line);
    let end = if guard.disarm() {
        SessionEnd::Timeout
    } else if worker_ok {
        SessionEnd::Done
    } else {
        SessionEnd::WorkerLost
    };
    (end, start_line)
}

/// Serve shim connections one at a time until `running` is cleared or the worker is lost. A
/// session that runs into the wall-clock limit is recorded in the UB log with status `timeout`
/// and the worker is started again for the sessions that follow.
fn relay_loop(
    listener: UnixListener,
    mut worker: Worker,
    spec: &WorkerSpec,
    guard: &SessionGuard,
    limit: Option<Duration>,
    running: &AtomicBool,
    ub_log: &Path,
) {
    let own_pid = std::process::id();
    while running.load(Ordering::Acquire) {
        let stream = match listener.accept() {
            Ok((s, _)) => s,
            Err(_) => break,
        };
        if !running.load(Ordering::Acquire) {
            break;
        }
        let client_pid = peer_pid(&stream).filter(|p| *p != own_pid);
        let (end, start_line) = run_guarded_session(stream, &mut worker, guard, limit, client_pid);
        match end {
            SessionEnd::Done => {}
            SessionEnd::WorkerLost => break,
            SessionEnd::Timeout => {
                let argv = parse_start_argv(&start_line);
                let secs = limit.map_or(0, |d| d.as_secs());
                let detail = format!("no result within {secs} s of wall clock; worker killed");
                append_ub_log(ub_log, "timeout", 0, 0, &detail, &argv);
                eprintln!("[diff-curl] timeout: {} ({detail})", timeout_label(&argv));
                worker.kill();
                worker = match spec.spawn() {
                    Ok(w) => w,
                    Err(e) => {
                        eprintln!("[diff-curl] {e}");
                        return;
                    }
                };
            }
        }
    }
    worker.quit();
}

/// Test number of a curl command line written by `runtests.pl`, which traces every test to
/// `<logdir>/trace<num>` unless the test asks for no output.
fn argv_test_number(argv: &[String]) -> Option<u32> {
    argv.iter().find_map(|a| {
        let digits = a.rsplit('/').next()?.strip_prefix("trace")?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        digits.parse().ok()
    })
}

fn timeout_label(argv: &[String]) -> String {
    match argv_test_number(argv) {
        Some(n) => n.to_string(),
        None => format!("? ({})", argv.join(" ")),
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
struct RuntestsSummary {
    passed: Vec<String>,
    failed: Vec<String>,
    skipped: Vec<String>,
}

fn parse_runtests_am_output(lines: &[String]) -> RuntestsSummary {
    let mut sum = RuntestsSummary::default();
    for raw in lines {
        let line = raw.trim();
        if let Some(rest) = line.strip_prefix("PASS:") {
            sum.passed.push(rest.trim().to_string());
        } else if let Some(rest) = line.strip_prefix("FAIL:") {
            sum.failed.push(rest.trim().to_string());
        } else if let Some(rest) = line
            .strip_prefix("SKIP:")
            .or_else(|| line.strip_prefix("SKIPPED:"))
        {
            sum.skipped.push(rest.trim().to_string());
        } else if line.ends_with(" FAILED") || line.ends_with(" FAILED!") {
            // `runtests.pl -am` reports exit-code / server mismatches as `<num>: <reason> FAILED`,
            // and a comparison with nothing to compare (the transfer never reached the server)
            // as `<num>: <reason> FAILED!`.
            if let Some((lhs, _)) = line.split_once(':') {
                if !lhs.is_empty() && lhs.bytes().all(|b| b.is_ascii_digit()) {
                    sum.failed.push(line.to_string());
                }
            }
        }
    }
    sum
}

#[derive(Debug, Default, PartialEq, Eq)]
struct UbLogSummary {
    ub: usize,
    oof: usize,
    /// Invocations killed at the wall-clock limit, by test number where the command line has one.
    timeouts: Vec<String>,
    leaks: usize,
}

fn parse_ub_log(text: &str) -> UbLogSummary {
    let mut sum = UbLogSummary::default();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(obj) = parse_str(trimmed) {
            match obj.get_str("status") {
                Some("ub") => sum.ub += 1,
                Some("oof") => sum.oof += 1,
                Some("timeout") => {
                    let argv: Vec<String> = obj
                        .get_array("argv")
                        .unwrap_or_default()
                        .iter()
                        .filter_map(|a| a.as_str().map(String::from))
                        .collect();
                    sum.timeouts.push(timeout_label(&argv));
                }
                _ => {}
            }
            if obj.get_i64("leaked_heap").unwrap_or(0) > 0 {
                sum.leaks += 1;
            }
        }
    }
    sum
}

fn format_summary_json(rt: &RuntestsSummary, ub: &UbLogSummary, runtests_rc: i32) -> String {
    let arr = |xs: &[String]| -> String {
        let body = xs
            .iter()
            .map(|s| json_str(s))
            .collect::<Vec<_>>()
            .join(",");
        format!("[{body}]")
    };
    format!(
        "{{\n  \"pass\": {},\n  \"fail\": {},\n  \"skip\": {},\n  \"ub\": {},\n  \"oof\": {},\n  \"timeout\": {},\n  \"leaks\": {},\n  \"runtests_exit_code\": {},\n  \"passed_tests\": {},\n  \"failed_tests\": {},\n  \"skipped_tests\": {},\n  \"timeout_tests\": {}\n}}\n",
        rt.passed.len(),
        rt.failed.len(),
        rt.skipped.len(),
        ub.ub,
        ub.oof,
        ub.timeouts.len(),
        ub.leaks,
        runtests_rc,
        arr(&rt.passed),
        arr(&rt.failed),
        arr(&rt.skipped),
        arr(&ub.timeouts),
    )
}

pub fn run_from_args(raw: &[String]) -> ExitCode {
    let cfg = match parse_args(raw) {
        Ok(Some(c)) => c,
        Ok(None) => {
            print_usage();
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
            eprintln!("[diff-curl] {e}");
            return ExitCode::FAILURE;
        }
    };
    let cwd = env::current_dir().unwrap_or_else(|_| root.clone());

    let default_olean = root.join(".lake/build/lib/lean/Curl/Code/All.olean");
    let worker_source: (&str, String) = if let Some(ref m) = cfg.module {
        ("--module", m.clone())
    } else if let Some(ref p) = cfg.ir {
        let ir_path = resolve_abs(&cwd, p);
        if !ir_path.exists() {
            eprintln!("[diff-curl] IR path not found: {}", ir_path.display());
            return ExitCode::FAILURE;
        }
        ("--ir", ir_path.to_string_lossy().into_owned())
    } else if default_olean.is_file() {
        ("--module", "Curl.Code.All".to_string())
    } else {
        let ir_path = pick_default_path(&root, "build/curl-full-ir", "build/optA-ir");
        if !ir_path.exists() {
            eprintln!(
                "[diff-curl] neither {} nor {} found. Run `lake build CurlAll` first.",
                default_olean.display(),
                ir_path.display()
            );
            return ExitCode::FAILURE;
        }
        ("--ir", ir_path.to_string_lossy().into_owned())
    };

    let curl_tests_dir = match &cfg.curl_tests {
        Some(p) => resolve_abs(&cwd, p),
        None => pick_default_path(
            &root,
            "build/curl-full/tests",
            "build/upstream-latest/curl/tests",
        ),
    };
    if !curl_tests_dir.is_dir() {
        eprintln!(
            "[diff-curl] curl tests directory not found: {}",
            curl_tests_dir.display()
        );
        return ExitCode::FAILURE;
    }

    let ref_curl = match &cfg.ref_curl {
        Some(p) => resolve_abs(&cwd, p),
        None => pick_default_path(
            &root,
            "build/curl-full/src/curl",
            "build/optA-noasm/obj/curl/src/curl",
        ),
    };
    if !ref_curl.is_file() {
        eprintln!(
            "[diff-curl] reference curl binary not found: {}",
            ref_curl.display()
        );
        return ExitCode::FAILURE;
    }

    let runtests_pl = match find_runtests_pl(&root, &curl_tests_dir) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("[diff-curl] {e}");
            return ExitCode::FAILURE;
        }
    };

    let test_args: Vec<String> = if let Some(ref spec) = cfg.tests {
        spec.split_whitespace()
            .map(String::from)
            .chain(cfg.exclude.iter().map(|n| format!("!{n}")))
            .collect()
    } else if let Some((sidx, stot)) = cfg.shard {
        let data_dir = match find_data_dir(&root, &curl_tests_dir, &runtests_pl) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("[diff-curl] {e}");
                return ExitCode::FAILURE;
            }
        };
        let all_nums = match discover_numeric_tests(&data_dir) {
            Ok(ns) => ns,
            Err(e) => {
                eprintln!("[diff-curl] {e}");
                return ExitCode::FAILURE;
            }
        };
        let mut slice = compute_shard(&all_nums, sidx, stot);
        let in_shard = slice.len();
        slice.retain(|n| !cfg.exclude.contains(n));
        println!(
            "[diff-curl] Shard {sidx}/{stot}: {} tests (out of {}; {} excluded)",
            slice.len(),
            all_nums.len(),
            in_shard - slice.len()
        );
        slice.into_iter().map(|n| n.to_string()).collect()
    } else {
        Vec::new()
    };

    // 1. Prepare <out-dir>, socket path, UB log, and cproof-curl symlink.
    let out_dir = if cfg.out_dir.is_absolute() {
        cfg.out_dir.clone()
    } else {
        cwd.join(&cfg.out_dir)
    };
    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!(
            "[diff-curl] failed to create out dir {}: {e}",
            out_dir.display()
        );
        return ExitCode::FAILURE;
    }
    let abs_out_dir = out_dir.canonicalize().unwrap_or(out_dir);
    let abs_sock = abs_out_dir.join("worker.sock");
    let abs_shim = abs_out_dir.join("cproof-curl");
    let abs_ub_log = abs_out_dir.join("ub_log.jsonl");
    let _ = fs::remove_file(&abs_sock);
    let _ = fs::remove_file(&abs_shim);
    let _ = fs::remove_file(&abs_ub_log);

    let self_exe = match env::current_exe() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("[diff-curl] failed to locate current_exe: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = symlink(&self_exe, &abs_shim) {
        eprintln!(
            "[diff-curl] failed to create shim symlink {} -> {}: {e}",
            abs_shim.display(),
            self_exe.display()
        );
        return ExitCode::FAILURE;
    }

    // 2. Spawn persistent Lean worker and wait for READY.
    let cproof = root.join(".lake/build/bin/cproof");
    if !cproof.is_file() {
        eprintln!(
            "[diff-curl] missing {}. Build first via `lake build cproof`.",
            cproof.display()
        );
        return ExitCode::FAILURE;
    }
    let lean_lib = root.join(".lake/build/lib/lean");
    let lean_path = match env::var("LEAN_PATH") {
        Ok(existing) if !existing.is_empty() => format!("{}:{existing}", lean_lib.display()),
        _ => lean_lib.to_string_lossy().into_owned(),
    };
    let mut worker_args: Vec<String> = vec![
        "run-curl-worker".to_string(),
        worker_source.0.to_string(),
        worker_source.1.clone(),
    ];
    for l in &cfg.libs {
        worker_args.extend(["--lib".to_string(), l.clone()]);
    }
    worker_args.extend(["--max-stack".to_string(), cfg.max_stack.to_string()]);
    let spec = WorkerSpec {
        program: cproof,
        args: worker_args,
        envs: vec![("LEAN_PATH".to_string(), lean_path)],
    };
    let worker = match spec.spawn() {
        Ok(w) => w,
        Err(e) => {
            eprintln!("[diff-curl] {e}");
            return ExitCode::FAILURE;
        }
    };

    // 3. Bind UnixListener and launch the sequential relay thread and the wall-clock guard.
    let listener = match UnixListener::bind(&abs_sock) {
        Ok(l) => l,
        Err(e) => {
            eprintln!(
                "[diff-curl] failed to bind socket {}: {e}",
                abs_sock.display()
            );
            worker.quit();
            return ExitCode::FAILURE;
        }
    };
    let wall_limit = cfg.wall_limit();
    if let Some(limit) = wall_limit {
        if limit.as_secs() <= cfg.timeout {
            eprintln!(
                "[diff-curl] note: --wall-secs {} is not above --timeout {}: an invocation is killed before curl's own --max-time can end it",
                limit.as_secs(),
                cfg.timeout
            );
        }
    }
    let guard = Arc::new(SessionGuard::default());
    let guard_watch = Arc::clone(&guard);
    let guard_handle = thread::spawn(move || guard_watch.watch());
    let running = Arc::new(AtomicBool::new(true));
    let running_relay = Arc::clone(&running);
    let guard_relay = Arc::clone(&guard);
    let ub_log_relay = abs_ub_log.clone();
    let relay_handle = thread::spawn(move || {
        relay_loop(
            listener,
            worker,
            &spec,
            &guard_relay,
            wall_limit,
            &running_relay,
            &ub_log_relay,
        )
    });

    // 4. Invoke curl's native `perl runtests.pl`.
    let mut perl_cmd = Command::new("perl");
    perl_cmd
        .arg(&runtests_pl)
        .args([
            "-a",
            "-n",
            "-am",
            &format!("-m={}", cfg.timeout),
            "-c",
        ])
        .arg(&abs_shim)
        .arg("-vc")
        .arg(&ref_curl)
        .args(&test_args)
        .current_dir(&curl_tests_dir)
        .env("CPROOF_CURL_SOCK", &abs_sock)
        .env("CPROOF_CURL_FUEL", cfg.fuel.to_string())
        .env("CPROOF_UB_LOG", &abs_ub_log)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let verbose = cfg.verbose;
    let (runtests_rc, captured_lines) = match perl_cmd.spawn() {
        Ok(mut child) => {
            let child_out = child.stdout.take().unwrap();
            let child_err = child.stderr.take().unwrap();
            let out_t = thread::spawn(move || {
                let mut lines = Vec::new();
                for line in BufReader::new(child_out).lines().map_while(Result::ok) {
                    if verbose {
                        println!("{line}");
                    }
                    lines.push(line);
                }
                lines
            });
            let err_t = thread::spawn(move || {
                let mut lines = Vec::new();
                for line in BufReader::new(child_err).lines().map_while(Result::ok) {
                    if verbose {
                        eprintln!("{line}");
                    }
                    lines.push(line);
                }
                lines
            });
            let rc = child
                .wait()
                .ok()
                .and_then(|st| st.code())
                .unwrap_or(-1);
            let mut all_lines = out_t.join().unwrap_or_default();
            all_lines.extend(err_t.join().unwrap_or_default());
            (rc, all_lines)
        }
        Err(e) => {
            eprintln!("[diff-curl] failed to spawn perl runtests.pl: {e}");
            (-1, Vec::new())
        }
    };

    // 5. Shut down relay & worker cleanly.
    running.store(false, Ordering::Release);
    let _ = UnixStream::connect(&abs_sock);
    let _ = relay_handle.join();
    guard.stop();
    let _ = guard_handle.join();
    let _ = fs::remove_file(&abs_sock);

    // 6. Save raw log, parse results, write summary.json, and report.
    let _ = fs::write(
        abs_out_dir.join("runtests.log"),
        captured_lines.join("\n") + "\n",
    );
    let rt_sum = parse_runtests_am_output(&captured_lines);
    let ub_text = fs::read_to_string(&abs_ub_log).unwrap_or_default();
    let ub_sum = parse_ub_log(&ub_text);
    let summary_json = format_summary_json(&rt_sum, &ub_sum, runtests_rc);
    let summary_path = abs_out_dir.join("summary.json");
    if let Err(e) = fs::write(&summary_path, &summary_json) {
        eprintln!(
            "[diff-curl] failed to write {}: {e}",
            summary_path.display()
        );
    }

    println!(
        "[diff-curl] PASS={} FAIL={} SKIP={} | UB={} OOF={} TIMEOUT={} LEAKS={} (runtests_rc={}, summary={})",
        rt_sum.passed.len(),
        rt_sum.failed.len(),
        rt_sum.skipped.len(),
        ub_sum.ub,
        ub_sum.oof,
        ub_sum.timeouts.len(),
        ub_sum.leaks,
        runtests_rc,
        summary_path.display()
    );
    for f in rt_sum.failed.iter().take(20) {
        eprintln!("  FAIL: {f}");
    }
    for t in ub_sum.timeouts.iter().take(20) {
        eprintln!("  TIMEOUT: {t}");
    }

    if rt_sum.failed.is_empty()
        && ub_sum.ub == 0
        && ub_sum.oof == 0
        && ub_sum.timeouts.is_empty()
        && runtests_rc == 0
    {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    use std::os::unix::process::ExitStatusExt;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn s(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn test_parse_args_and_shard() {
        assert_eq!(parse_args(&s(&["--help"])).unwrap(), None);
        let cfg = parse_args(&s(&[
            "--ir",
            "build/curl-full-ir",
            "--curl-tests",
            "build/curl-full/tests",
            "--ref-curl",
            "build/curl-full/src/curl",
            "--shard",
            "2/4",
            "--lib",
            "Mbedtls.All",
            "--lib=Zlib.All",
            "--exclude",
            "20 61",
            "--exclude=73",
            "--fuel=1000",
            "--max-stack",
            "128",
            "--timeout",
            "15",
            "--out-dir",
            "build/tmp-diff",
            "--verbose",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(cfg.shard, Some((2, 4)));
        assert_eq!(cfg.libs, vec!["Mbedtls.All", "Zlib.All"]);
        assert_eq!(cfg.exclude, vec![20, 61, 73]);
        assert!(parse_args(&s(&["--exclude", "20 x"])).is_err());
        assert_eq!(cfg.fuel, 1000);
        assert_eq!(cfg.max_stack, 128);
        assert_eq!(cfg.timeout, 15);
        assert!(cfg.verbose);

        // The wall-clock limit follows `--timeout` unless it is given; 0 switches it off.
        assert_eq!(cfg.wall_secs, None);
        assert_eq!(cfg.wall_limit(), Some(Duration::from_secs(90)));
        let wall = |xs: &[&str]| parse_args(&s(xs)).unwrap().unwrap().wall_limit();
        assert_eq!(wall(&[]), Some(Duration::from_secs(2 * DEFAULT_TIMEOUT_SECS + 60)));
        assert_eq!(wall(&["--timeout", "120"]), Some(Duration::from_secs(300)));
        assert_eq!(wall(&["--timeout", "120", "--wall-secs", "45"]), Some(Duration::from_secs(45)));
        assert_eq!(wall(&["--wall-secs=0"]), None);
        assert!(parse_args(&s(&["--wall-secs", "soon"])).is_err());

        assert!(parse_args(&s(&["--shard", "0/4"])).is_err());
        assert!(parse_args(&s(&["--shard", "5/4"])).is_err());
        assert!(parse_args(&s(&["--shard", "1/0"])).is_err());
        assert!(parse_args(&s(&["--tests", "1 2", "--shard", "1/2"])).is_err());
    }

    #[test]
    fn test_compute_shard_and_discover_tests() {
        let all: Vec<u32> = (1..=10).collect();
        let mut combined = Vec::new();
        for i in 1..=3 {
            combined.extend(compute_shard(&all, i, 3));
        }
        assert_eq!(combined, all);

        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = env::temp_dir().join(format!("cproof_shard_test_{}_{nanos}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        for name in ["test10", "test2", "test1", "DISABLED", "data10.c", "testfoo"] {
            fs::write(dir.join(name), b"").unwrap();
        }
        let found = discover_numeric_tests(&dir).unwrap();
        let _ = fs::remove_dir_all(&dir);
        assert_eq!(found, vec![1, 2, 10]);
    }

    #[test]
    fn test_parse_runtests_am_and_ub_log() {
        let lines = s(&[
            "PASS: 1 - simple HTTP GET",
            "FAIL: 2 - HTTP POST - data",
            "SKIP: 3 - requires IPv6",
            "SKIPPED: 4 - disabled",
            "PASS: 5 - headers",
            " 20: exit FAILED",
            " 241: protocol FAILED!",
            " Server glitch? Total curl failure? Returned: 28",
        ]);
        let rt = parse_runtests_am_output(&lines);
        assert_eq!(rt.passed.len(), 2);
        assert_eq!(
            rt.failed,
            vec!["2 - HTTP POST - data", "20: exit FAILED", "241: protocol FAILED!"]
        );
        assert_eq!(rt.skipped.len(), 2);

        let ub_jsonl = "\
{\"status\":\"ub\",\"exit_code\":0,\"leaked_heap\":0,\"detail\":\"oob\",\"argv\":[]}\n\
{\"status\":\"oof\",\"exit_code\":0,\"leaked_heap\":2,\"detail\":\"fuel\",\"argv\":[]}\n\
{\"status\":\"ok\",\"exit_code\":0,\"leaked_heap\":1,\"detail\":\"\",\"argv\":[]}\n\
{\"status\":\"timeout\",\"exit_code\":0,\"leaked_heap\":0,\"detail\":\"limit\",\"argv\":[\"-q\",\"--trace-ascii\",\"log/3/trace1083\",\"http://h/1083\"]}\n\
{\"status\":\"timeout\",\"exit_code\":0,\"leaked_heap\":0,\"detail\":\"limit\",\"argv\":[\"--version\"]}\n";
        let ub = parse_ub_log(ub_jsonl);
        // A timeout is a category of its own: neither UB nor out of fuel.
        assert_eq!(
            ub,
            UbLogSummary {
                ub: 1,
                oof: 1,
                timeouts: s(&["1083", "? (--version)"]),
                leaks: 2
            }
        );

        let js = format_summary_json(&rt, &ub, 1);
        let parsed = parse_str(&js).unwrap();
        assert_eq!(parsed.get_i64("pass"), Some(2));
        assert_eq!(parsed.get_i64("fail"), Some(3));
        assert_eq!(parsed.get_i64("skip"), Some(2));
        assert_eq!(parsed.get_i64("ub"), Some(1));
        assert_eq!(parsed.get_i64("oof"), Some(1));
        assert_eq!(parsed.get_i64("timeout"), Some(2));
        assert_eq!(parsed.get_i64("leaks"), Some(2));
        let listed: Vec<&str> = parsed
            .get_array("timeout_tests")
            .unwrap()
            .iter()
            .filter_map(|v| v.as_str())
            .collect();
        assert_eq!(listed, vec!["1083", "? (--version)"]);
    }

    /// A stand-in for `cproof run-curl-worker`: a shell script speaking the worker's side of the
    /// wire protocol.
    fn sh_worker(script: &str) -> WorkerSpec {
        WorkerSpec {
            program: PathBuf::from("sh"),
            args: s(&["-c", script]),
            envs: Vec::new(),
        }
    }

    fn start_guard() -> (Arc<SessionGuard>, thread::JoinHandle<()>) {
        let guard = Arc::new(SessionGuard::default());
        let watch = Arc::clone(&guard);
        (guard, thread::spawn(move || watch.watch()))
    }

    /// Whether `pid` has ended (a zombie waiting for its new parent counts as ended).
    fn process_gone(pid: u32) -> bool {
        match fs::read_to_string(format!("/proc/{pid}/stat")) {
            Err(_) => true,
            Ok(stat) => stat
                .rfind(')')
                .and_then(|i| stat[i + 1..].split_whitespace().next())
                .is_some_and(|state| state == "Z" || state == "X"),
        }
    }

    #[test]
    fn test_wall_limit_kills_computing_worker_and_restarts() {
        // The worker takes the START line, starts a child of its own, reports the child's pid as
        // an ordinary protocol line and then never answers: a transfer that never ends.
        let spec = sh_worker("echo READY; read start; sleep 600 & echo \"CHILD $!\"; wait");
        let mut worker = spec.spawn().unwrap();
        let worker_pid = worker.child.id();
        let (guard, guard_thread) = start_guard();

        let (client, server) = UnixStream::pair().unwrap();
        let client_t = thread::spawn(move || {
            let mut w: &UnixStream = &client;
            w.write_all(b"START 100 3 h:6375726c h:2d71 h:6c6f672f7472616365323431\n")
                .unwrap();
            let mut br = BufReader::new(&client);
            let mut line = String::new();
            br.read_line(&mut line).unwrap();
            let child_pid: u32 = line.trim().strip_prefix("CHILD ").unwrap().parse().unwrap();
            // The guard shuts the connection down when it strikes: end of stream, no DONE.
            let mut rest = String::new();
            assert_eq!(br.read_line(&mut rest).unwrap_or(0), 0);
            child_pid
        });

        let begun = Instant::now();
        let (end, start_line) = run_guarded_session(
            server,
            &mut worker,
            &guard,
            Some(Duration::from_millis(400)),
            None,
        );
        let elapsed = begun.elapsed();
        assert_eq!(end, SessionEnd::Timeout);
        assert!(elapsed >= Duration::from_millis(400), "struck early: {elapsed:?}");
        assert!(elapsed < Duration::from_secs(30), "limit not enforced: {elapsed:?}");
        assert_eq!(parse_start_argv(&start_line), s(&["-q", "log/trace241"]));
        assert_eq!(timeout_label(&parse_start_argv(&start_line)), "241");

        // The worker was killed by the guard (SIGKILL), with the whole of its process group.
        let child_pid = client_t.join().unwrap();
        assert_eq!(worker.child.wait().unwrap().signal(), Some(9));
        let deadline = Instant::now() + Duration::from_secs(10);
        while !(process_gone(worker_pid) && process_gone(child_pid)) {
            assert!(Instant::now() < deadline, "worker tree survived the limit");
            thread::sleep(Duration::from_millis(20));
        }

        // The next session gets a fresh worker and is not affected by the earlier strike.
        worker.kill();
        let spec_ok = sh_worker("echo READY; read start; echo 'DONE ok 0 0 h:'; read quit");
        let mut fresh = spec_ok.spawn().unwrap();
        let (client2, server2) = UnixStream::pair().unwrap();
        let client2_t = thread::spawn(move || {
            let mut w: &UnixStream = &client2;
            w.write_all(b"START 100 1 h:6375726c\n").unwrap();
            let mut line = String::new();
            BufReader::new(&client2).read_line(&mut line).unwrap();
            line
        });
        let (end2, _) = run_guarded_session(
            server2,
            &mut fresh,
            &guard,
            Some(Duration::from_secs(60)),
            None,
        );
        assert_eq!(end2, SessionEnd::Done);
        assert_eq!(client2_t.join().unwrap(), "DONE ok 0 0 h:\n");
        assert!(fresh.child.try_wait().unwrap().is_none(), "worker killed without a timeout");
        fresh.quit();

        guard.stop();
        guard_thread.join().unwrap();
    }

    #[test]
    fn test_wall_limit_kills_client_blocked_in_host_call() {
        // The worker asks for a system call and waits for the reply; the shim (here: `sleep`)
        // sits in that call for ever and never replies, so the relay waits on the client.
        let spec = sh_worker("echo READY; read start; echo 'REQ poll'; read reply; sleep 600");
        let mut worker = spec.spawn().unwrap();
        let mut shim = Command::new("sleep").arg("600").spawn().unwrap();
        let (guard, guard_thread) = start_guard();

        let (client, server) = UnixStream::pair().unwrap();
        // With a socket pair the peer is this very process, which the relay never kills.
        assert_eq!(peer_pid(&server), Some(std::process::id()));
        let client_t = thread::spawn(move || {
            let mut w: &UnixStream = &client;
            w.write_all(b"START 100 1 h:6375726c\n").unwrap();
            let mut br = BufReader::new(&client);
            let mut line = String::new();
            br.read_line(&mut line).unwrap();
            assert_eq!(line, "REQ poll\n");
            let mut rest = String::new();
            assert_eq!(br.read_line(&mut rest).unwrap_or(0), 0);
        });

        let begun = Instant::now();
        let (end, _) = run_guarded_session(
            server,
            &mut worker,
            &guard,
            Some(Duration::from_millis(400)),
            Some(shim.id()),
        );
        assert_eq!(end, SessionEnd::Timeout);
        assert!(begun.elapsed() < Duration::from_secs(30));
        assert_eq!(shim.wait().unwrap().signal(), Some(9));
        assert_eq!(worker.child.wait().unwrap().signal(), Some(9));
        client_t.join().unwrap();
        worker.kill();

        guard.stop();
        guard_thread.join().unwrap();
    }

    #[test]
    fn test_no_wall_limit_and_lost_worker() {
        // Without a limit nothing is armed; a worker that dies by itself is `WorkerLost`, which
        // is not a timeout.
        let spec = sh_worker("echo READY; read start; exit 3");
        let mut worker = spec.spawn().unwrap();
        let (guard, guard_thread) = start_guard();
        let (client, server) = UnixStream::pair().unwrap();
        let mut w: &UnixStream = &client;
        w.write_all(b"START 100 1 h:6375726c\n").unwrap();
        let (end, _) = run_guarded_session(server, &mut worker, &guard, None, None);
        assert_eq!(end, SessionEnd::WorkerLost);
        assert_eq!(worker.child.wait().unwrap().code(), Some(3));
        worker.quit();
        guard.stop();
        guard_thread.join().unwrap();

        assert!(sh_worker("echo NOPE; sleep 600").spawn().is_err());
        assert!(sh_worker("exit 0").spawn().is_err());
    }

    #[test]
    fn test_relay_one_session_roundtrip() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let sock_path = env::temp_dir().join(format!(
            "cproof_relay_test_{}_{nanos}.sock",
            std::process::id()
        ));
        let _ = fs::remove_file(&sock_path);
        let listener = UnixListener::bind(&sock_path).unwrap();

        let sp = sock_path.clone();
        let client_t = thread::spawn(move || {
            let mut s = UnixStream::connect(&sp).unwrap();
            s.write_all(b"START 100 1 h:6375726c\n").unwrap();
            s.flush().unwrap();
            let mut br = BufReader::new(&s);
            let mut l1 = String::new();
            br.read_line(&mut l1).unwrap();
            assert_eq!(l1, "OUT 1 h:6f6b\n");
            let mut l2 = String::new();
            br.read_line(&mut l2).unwrap();
            assert_eq!(l2, "REQ getpid\n");
            let mut w: &UnixStream = &s;
            w.write_all(b"RES 0 1234 i:0 h: b:0\n").unwrap();
            w.flush().unwrap();
            let mut l3 = String::new();
            br.read_line(&mut l3).unwrap();
            assert_eq!(l3, "DONE ok 0 0 h:\n");
        });

        let (server_stream, _) = listener.accept().unwrap();
        let mut worker_in = Vec::<u8>::new();
        let mut worker_out = Cursor::new(b"OUT 1 h:6f6b\nREQ getpid\nDONE ok 0 0 h:\n".as_slice());
        let mut start_line = String::new();
        assert!(relay_one_session(
            server_stream,
            &mut worker_in,
            &mut worker_out,
            &mut start_line
        ));
        assert_eq!(start_line, "START 100 1 h:6375726c\n");
        assert!(parse_start_argv(&start_line).is_empty());
        client_t.join().unwrap();
        let _ = fs::remove_file(&sock_path);

        assert_eq!(
            String::from_utf8(worker_in).unwrap(),
            "START 100 1 h:6375726c\nRES 0 1234 i:0 h: b:0\n"
        );
    }
}

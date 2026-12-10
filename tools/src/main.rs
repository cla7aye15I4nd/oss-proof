//! `oss-proof` — Pure-`std` Rust CLI for `c-proof` tooling.
//!
//! Zero external crates (`[dependencies]` empty).

#[path = "../../tcb/c2lean/mod.rs"]
mod c2lean;
mod diff;
mod diff_curl;
mod footprint;
mod os_bridge;
mod watchdog;

use std::env;
use std::path::Path;
use std::process::ExitCode;

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn print_usage() {
    eprintln!(
        "\
oss-proof {VERSION} — Pure-std Rust tooling for c-proof

Usage: oss-proof <SUBCOMMAND> [OPTIONS]

Subcommands:
  c2lean        Mechanical Clang AST to Lean 4 Core-IR translator
  diff          Unified Lean-vs-Clang differential test runner (corpus + CLI projects)
  diff-curl     Run curl's native runtests.pl suite via persistent Lean Core-IR worker
  run-curl      One-shot live execution of translated curl Core-IR with Linux OS bridge
  curl-shim     Drop-in curl shim mode (also activated when invoked as `cproof-curl`)
  footprint     Whole-stack Core-IR translation, CLI reachability, and hazard analysis
  watchdog      Process-tree memory (RSS+Swap + host MemAvailable) & timeout guard

Options:
  -h, --help     Show this help message
  -V, --version  Print version"
    );
}

fn dispatch(args: &[String]) -> ExitCode {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    if matches!(args[0].as_str(), "-V" | "--version") {
        println!("oss-proof {VERSION}");
        return ExitCode::SUCCESS;
    }
    match args[0].as_str() {
        "c2lean" => c2lean::run_from_args(&args[1..]),
        "diff" => diff::run_from_args(&args[1..]),
        "diff-curl" => diff_curl::run_from_args(&args[1..]),
        "run-curl" => os_bridge::run_oneshot_from_args(&args[1..]),
        "curl-shim" => os_bridge::run_curl_shim(&args[1..]),
        "footprint" => footprint::run_from_args(&args[1..]),
        "watchdog" => watchdog::run_from_args(&args[1..]),
        other => {
            eprintln!("error: unknown subcommand `{other}` (try `oss-proof --help`)");
            ExitCode::from(2)
        }
    }
}

fn is_curl_shim_argv0(argv0: &str) -> bool {
    let base = Path::new(argv0)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    matches!(base, "cproof-curl" | "oss-proof-curl-shim")
}

fn main() -> ExitCode {
    let mut all_args = env::args();
    let argv0 = all_args.next().unwrap_or_default();
    let args: Vec<String> = all_args.collect();
    if is_curl_shim_argv0(&argv0) {
        return os_bridge::run_curl_shim(&args);
    }
    dispatch(&args)
}

#[cfg(test)]
mod cli_tests {
    use super::*;

    fn s(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn test_dispatch_help_and_version() {
        assert_eq!(dispatch(&[]), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["--version"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["c2lean", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["diff", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["diff-curl", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["run-curl", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["watchdog", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["unknown-subcmd"])), ExitCode::from(2));
        assert!(is_curl_shim_argv0("/tmp/curl-diff/cproof-curl"));
        assert!(is_curl_shim_argv0("oss-proof-curl-shim"));
        assert!(!is_curl_shim_argv0("/usr/bin/oss-proof"));
    }
}

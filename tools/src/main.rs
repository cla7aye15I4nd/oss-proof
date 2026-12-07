//! `oss-proof` — Pure-`std` Rust CLI for `c-proof` tooling.
//!
//! Zero external crates (`[dependencies]` empty).

mod binary_equal;
mod c2lean;
#[allow(dead_code)]
mod common;

use std::env;
use std::process::ExitCode;

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn print_usage() {
    eprintln!(
        "\
oss-proof {VERSION} — Pure-std Rust tooling for c-proof

Usage: oss-proof <SUBCOMMAND> [OPTIONS]

Subcommands:
  c2lean        Mechanical Clang AST to Lean 4 Core-IR / C DSL translator
  binary-equal  Verify Lean Core.EmitC output compiles byte-for-byte equal to upstream .o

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
        "binary-equal" => binary_equal::run_from_args(&args[1..]),
        other => {
            eprintln!("error: unknown subcommand `{other}` (try `oss-proof --help`)");
            ExitCode::from(2)
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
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
        assert_eq!(dispatch(&s(&["binary-equal", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["unknown-subcmd"])), ExitCode::from(2));
    }
}

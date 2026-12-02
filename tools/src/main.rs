//! `oss-proof` — Unified pure-`std` Rust CLI for `oss-proof` tooling.
//!
//! Zero external crates (`[dependencies]` empty). Dispatches subcommands:
//!   - `c2lean`              : Mechanical Clang AST to Lean 4 `C99.DSL` translator
//!   - `compression-objects` : Compare Lean translations with upstream brotli/zstd CMake archives
//!   - `proof-driver`        : Whole-library C-in-Lean proof orchestrator & `SepLogic.PCM` synthesizer
//!   - `shard-translation`   : Deterministic N-way sharding, archive disambiguation, TU cache
//!   - `symbol-audit`        : ELF export symbol & external libc import coverage audit
//!   - `translate`           : Batch translation pipeline (`build`, `batch`, `registered`, `report`, ...)
//!   - `translate-batch`     : Batch archive-member translator (`inventory`/`run`/`emit`/`compare`/`merge-shards`)
//!   - `ub-audit`            : Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB scanner
//!   - `upstream-diff`       : Check upstream pins in `lakefile.toml` against remote default branches

mod c2lean;
mod common;
mod compression_objects;
mod proof_driver;
mod symbol_audit;
mod translate;
mod ub_audit;
mod upstream_diff;

use std::env;
use std::process::ExitCode;

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn print_usage() {
    eprintln!(
        "\
oss-proof {VERSION} — Unified pure-std Rust tooling for oss-proof

Usage: oss-proof <SUBCOMMAND> [OPTIONS]

Subcommands:
  c2lean               Mechanical Clang AST to Lean 4 C99.DSL translator
  compression-objects  Compare Lean translations with upstream brotli/zstd archives
  proof-driver         Whole-library C-in-Lean proof orchestrator, deduplicator,
                       SCC/wave planner, SepLogic.PCM synthesizer, and verifier
  shard-translation    Deterministic N-way sharding, cache keys, and workflow matrix
  symbol-audit         ELF export symbol and external libc import coverage audit
  translate            Batch translation tools (build, batch, cc, registered,
                       dependencies, report, round, update, shard)
  translate-batch      Translate static archive members through Clang/c2lean/Lean
  ub-audit             Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB scanner
  upstream-diff        Check moving upstream pins against remote default branches

Options:
  -h, --help     Show this help message
  -V, --version  Print version

Run `oss-proof <SUBCOMMAND> --help` for subcommand-specific options."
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
        "compression-objects" => compression_objects::run_from_args(&args[1..]),
        "proof-driver" => proof_driver::run_from_args(&args[1..]),
        "shard-translation" => translate::shard::run_shard_from_args(&args[1..]),
        "symbol-audit" => symbol_audit::run_from_args(&args[1..]),
        "translate" => translate::run_from_args(&args[1..]),
        "translate-batch" => translate::batch::run_batch_from_args(&args[1..]),
        "ub-audit" => ub_audit::run_from_args(&args[1..]),
        "upstream-diff" => upstream_diff::run_from_args(&args[1..]),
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
        assert_eq!(dispatch(&s(&["compression-objects", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["proof-driver", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["shard-translation", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["symbol-audit", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "build", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "registered", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "dependencies", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "report", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "round", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate", "update", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["translate-batch", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["ub-audit", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["upstream-diff", "--help"])), ExitCode::SUCCESS);
        assert_eq!(dispatch(&s(&["unknown-subcmd"])), ExitCode::from(2));
    }
}

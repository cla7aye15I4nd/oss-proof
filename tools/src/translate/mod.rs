//! Batch translation pipeline, reference build staging, sharding, reporting,
//! and maintained DSL update tools.
//!
//! Pure-`std` Rust replacement for `scripts/translation_*.py` and `scripts/shard_translation.py`.

pub mod ar;
pub mod aux;
pub mod batch;
pub mod build;
pub mod elf;
pub mod report;
pub mod shard;

#[cfg(test)]
mod tests;

use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof translate <SUBCOMMAND> [OPTIONS]

Batch C-to-Lean translation pipeline and roadmap tooling.

Subcommands:
  build         Build staged frontend or reference static archives + compile_commands.json
  batch         Translate archive members through inventory/generate/emit/compare/merge-shards
  cc            Compiler wrapper used during configure/make reference builds
  registered    Verify registered upstream units against their configured archive members
  dependencies  Check pkg-config static link names against the translation roadmap
  report        Aggregate translation coverage and rank recurring diagnostics
  round         Run bounded translation roadmap rounds across configured projects
  update        Preview body-only updates to maintained C99.DSL functions
  shard         Deterministic N-way sharding, cache keys, DSL hash, and workflow matrix

Run `oss-proof translate <SUBCOMMAND> --help` for subcommand options."
    );
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    let res = match args[0].as_str() {
        "build" => build::cmd_build(&args[1..]),
        "batch" => batch::run_batch_cli(&args[1..]),
        "cc" => build::cmd_cc(&args[1..]),
        "registered" => aux::cmd_registered(&args[1..]),
        "dependencies" => aux::cmd_dependencies(&args[1..]),
        "report" => report::cmd_report(&args[1..]),
        "round" => aux::cmd_round(&args[1..]),
        "update" => aux::cmd_update(&args[1..]),
        "shard" => shard::run_shard_cli(&args[1..]),
        other => {
            eprintln!("error: unknown translate subcommand `{other}` (try `oss-proof translate --help`)");
            return ExitCode::from(2);
        }
    };
    match res {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}

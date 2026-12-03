//! `proof-driver` — Pure-`std` multi-threaded Rust whole-library C-in-Lean proof orchestrator,
//! header `static inline` deduplicator, Tarjan SCC/wave planner, `SepLogic.PCM` synthesizer,
//! and bounded-RSS Lean 4 verification runner.

mod classify;
mod dag;
mod dedup;
mod harvest;
pub(crate) mod json;
mod parser;
mod segments;
mod synth;
mod verify;

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::Instant;

use classify::{classify_bottom_up, extract_all_features, FnAnalysis, Tier};
use dag::{build_call_graph_and_waves, dag_library_to_json, summarize_waves, CallGraphResult};
use dedup::{dedup_library_to_json, emit_dedup_plan, parse_and_deduplicate_library, DedupLibrary};
use harvest::{harvest_outcome_to_json, run_harvest, HarvestConfig};
use json::{to_pretty_string, JsonValue};
use parser::{discover_files, DiscoveredFile};
use synth::{synthesize_library, SynthLibraryReport, SynthMode};
use verify::{verify_directory, verify_summary_to_json};

// ---------------------------------------------------------------------------
// Process Peak RSS Helper (Linux `/proc/self/status` VmHWM)
// ---------------------------------------------------------------------------

fn read_self_peak_rss_mb() -> f64 {
    if let Ok(content) = fs::read_to_string("/proc/self/status") {
        for line in content.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(kb_str) = rest.split_whitespace().next() {
                    if let Ok(kb) = kb_str.parse::<u64>() {
                        return kb as f64 / 1024.0;
                    }
                }
            }
        }
    }
    0.0
}

fn default_threads() -> usize {
    thread::available_parallelism()
        .map(|n| n.get().min(8))
        .unwrap_or(4)
}

// ---------------------------------------------------------------------------
// CLI Parsing
// ---------------------------------------------------------------------------

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof proof-driver <SUBCOMMAND> [OPTIONS]

Pure-std multi-threaded Rust C-in-Lean proof orchestrator, header static-inline
deduplicator, Tarjan SCC/wave planner, SepLogic.PCM proof synthesizer, and
bounded-RSS Lean 4 verifier.

Subcommands:
  scan <dir>... [--threads N] [--project NAME] [--json <out>]
      Parse all *.c.lean/*.h.lean files, deduplicate, compute SCC/waves, and
      classify every function into C0–C5.

  dedup <dir>... [--threads N] [--project NAME] [--json <out>] [--emit-plan <dir>]
      Deduplicate identical c_fn definitions by (name, normalized_sig, FNV-1a hash),
      separating unique core .c functions, shared header static inline functions,
      and distinct-body name collisions.

  dag <dir>... [--threads N] [--project NAME] [--json <out>]
      Build the deduplicated call graph, run iterative Tarjan SCC decomposition,
      and partition all functions into bottom-up topological proving waves.

  synth <dir>... --out <out_dir> [--engine pcm] [--project NAME]
        [--module-prefix MOD] [--mode per-fn|per-unit] [--threads N] [--json <out>]
      Synthesize standalone SepLogic.PCM.AutoPCM Lean 4 proof modules (zero sorry)
      for all supported C0, C1 & C2 patterns plus per-project manifest.json.

  segments <lean-output|->... [--json <out>] [--strict]
      Read the PCM_STATS / PCM_STUCK / PCM_JOIN_SKIPPED lines that pcm_big and pcm_seg
      print (all runs under `set_option pcm.big.trace true`) and print one row per
      theorem: closed or not, joins, and where each open goal stands. --strict exits 1
      if any goal is open.

  harvest --project <Name> [--max-fns N] [--max-tus N] [--dry-run]
          [--verify-cmd <cmd>] [--public-only[=true|false]] [--no-public-only]
          [--root <repo>] [--threads N] [--json <out>]
      End-to-end auto-prover: inject wide Verus-style contracts into Code/*.c.lean,
      generate SepLogic.PCM.ContractBridge proofs in Proof/AutoHarvest.lean, run
      verify-and-auto-prune, and update tools/symbol_exclusions.json.

  verify <dir> --lean-cwd <repo> [--jobs N] [--max-rss-mb M] [--timeout-s S] [--json <out>]
      Execute `lake env lean -DwarningAsError=true` with bounded concurrency,
      pre-flight soundness checks, and Linux /proc/<pid>/status VmRSS limits."
    );
}

fn parse_usize_arg(flag: &str, val: &str) -> Result<usize, String> {
    let n: usize = val
        .parse()
        .map_err(|_| format!("invalid integer for {}: `{}`", flag, val))?;
    if n == 0 {
        return Err(format!("{} must be >= 1", flag));
    }
    Ok(n)
}

fn parse_u64_arg(flag: &str, val: &str) -> Result<u64, String> {
    let n: u64 = val
        .parse()
        .map_err(|_| format!("invalid integer for {}: `{}`", flag, val))?;
    if n == 0 {
        return Err(format!("{} must be >= 1", flag));
    }
    Ok(n)
}

fn parse_f64_arg(flag: &str, val: &str) -> Result<f64, String> {
    let v: f64 = val
        .parse()
        .map_err(|_| format!("invalid number for {}: `{}`", flag, val))?;
    if !v.is_finite() || v <= 0.0 {
        return Err(format!("{} must be > 0", flag));
    }
    Ok(v)
}

fn write_json_if_requested(path: Option<&Path>, val: &JsonValue) -> Result<(), String> {
    if let Some(out_path) = path {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!("failed to create directory {}: {}", parent.display(), e)
                })?;
            }
        }
        fs::write(out_path, to_pretty_string(val))
            .map_err(|e| format!("failed to write {}: {}", out_path.display(), e))?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-Library Pipeline Driver
// ---------------------------------------------------------------------------

struct AnalyzedLibrary {
    dedup: DedupLibrary,
    dag: CallGraphResult,
    analyses: Vec<FnAnalysis>,
    elapsed_sec: f64,
}

fn group_discovered_by_library(files: Vec<DiscoveredFile>) -> BTreeMap<String, Vec<DiscoveredFile>> {
    let mut map: BTreeMap<String, Vec<DiscoveredFile>> = BTreeMap::new();
    for f in files {
        map.entry(f.library.clone()).or_default().push(f);
    }
    map
}

fn analyze_one_library(
    lib_name: String,
    files: &[DiscoveredFile],
    threads: usize,
) -> Result<AnalyzedLibrary, String> {
    let t0 = Instant::now();
    let dedup = parse_and_deduplicate_library(lib_name, files, threads)?;
    let mut analyses = extract_all_features(&dedup, threads);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);
    Ok(AnalyzedLibrary {
        dedup,
        dag,
        analyses,
        elapsed_sec: t0.elapsed().as_secs_f64(),
    })
}

fn count_tiers(lib: &DedupLibrary, analyses: &[FnAnalysis], non_inline_only: bool) -> [usize; 6] {
    let mut counts = [0usize; 6];
    for (i, a) in analyses.iter().enumerate() {
        if non_inline_only && lib.canonical_fns[i].rep.is_inline {
            continue;
        }
        counts[a.tier as usize] += 1;
    }
    counts
}

fn tier_counts_json(counts: &[usize; 6]) -> JsonValue {
    let mut m = BTreeMap::new();
    for t in Tier::ALL {
        m.insert(t.short_name().to_string(), JsonValue::usize(counts[t as usize]));
    }
    m.insert(
        "CLASS_4_HARD_compat".to_string(),
        JsonValue::usize(counts[Tier::C4 as usize] + counts[Tier::C5 as usize]),
    );
    m.insert(
        "C0_to_C3".to_string(),
        JsonValue::usize(
            counts[Tier::C0 as usize]
                + counts[Tier::C1 as usize]
                + counts[Tier::C2 as usize]
                + counts[Tier::C3 as usize],
        ),
    );
    JsonValue::Object(m)
}

// ---------------------------------------------------------------------------
// Subcommand 1: `scan`
// ---------------------------------------------------------------------------

fn cmd_scan(args: &[String]) -> Result<ExitCode, String> {
    let mut dirs = Vec::new();
    let mut threads = default_threads();
    let mut json_out: Option<PathBuf> = None;
    let mut project_override: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--threads" => {
                i += 1;
                let v = args.get(i).ok_or("--threads requires a value")?;
                threads = parse_usize_arg("--threads", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a name")?;
                project_override = Some(v.clone());
            }
            other if other.starts_with("--threads=") => {
                threads = parse_usize_arg("--threads", &other[10..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with("--project=") => {
                project_override = Some(other[10..].to_string());
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option for `scan`: {}", other));
            }
            path => dirs.push(PathBuf::from(path)),
        }
        i += 1;
    }
    if dirs.is_empty() {
        return Err("scan requires at least one <dir> or file path".to_string());
    }

    let t_all = Instant::now();
    let discovered = discover_files(&dirs, project_override.as_deref(), None)?;
    if discovered.is_empty() {
        return Err("no *.c.lean or *.h.lean files found".to_string());
    }
    let by_lib = group_discovered_by_library(discovered);

    println!(
        "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>5} {:>5} {:>5} {:>5} {:>5} {:>5} | {:>6}",
        "Library", "TUs", "RawFns", "UniqFns", "Core.c", "C0", "C1", "C2", "C3", "C4", "C5", "Time"
    );
    println!("{}", "-".repeat(104));

    let mut total_tus = 0usize;
    let mut total_raw = 0usize;
    let mut total_uniq = 0usize;
    let mut total_core = 0usize;
    let mut agg_uniq = [0usize; 6];
    let mut agg_core = [0usize; 6];
    let mut lib_jsons = Vec::new();

    for (lib_name, files) in by_lib {
        let res = analyze_one_library(lib_name, &files, threads)?;
        let tc = count_tiers(&res.dedup, &res.analyses, false);
        let tc_core = count_tiers(&res.dedup, &res.analyses, true);

        total_tus += res.dedup.tu_count;
        total_raw += res.dedup.raw_fn_instances;
        total_uniq += res.dedup.unique_count();
        total_core += res.dedup.non_inline_unique_count();
        for k in 0..6 {
            agg_uniq[k] += tc[k];
            agg_core[k] += tc_core[k];
        }

        println!(
            "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>5} {:>5} {:>5} {:>5} {:>5} {:>5} | {:>5.2}s",
            res.dedup.library,
            res.dedup.tu_count,
            res.dedup.raw_fn_instances,
            res.dedup.unique_count(),
            res.dedup.non_inline_unique_count(),
            tc[0],
            tc[1],
            tc[2],
            tc[3],
            tc[4],
            tc[5],
            res.elapsed_sec
        );

        lib_jsons.push(JsonValue::obj([
            ("library", JsonValue::str(&res.dedup.library)),
            ("tus", JsonValue::usize(res.dedup.tu_count)),
            ("headers", JsonValue::usize(res.dedup.header_count)),
            ("raw_fn_instances", JsonValue::usize(res.dedup.raw_fn_instances)),
            ("unique_functions", JsonValue::usize(res.dedup.unique_count())),
            ("non_inline_unique", JsonValue::usize(res.dedup.non_inline_unique_count())),
            ("bloat_factor", JsonValue::f64_round(res.dedup.bloat_factor(), 2)),
            ("elapsed_sec", JsonValue::f64_round(res.elapsed_sec, 4)),
            ("unique_tiers", tier_counts_json(&tc)),
            ("non_inline_tiers", tier_counts_json(&tc_core)),
        ]));
    }

    let elapsed_all = t_all.elapsed().as_secs_f64();
    let peak_rss = read_self_peak_rss_mb();

    println!("{}", "=".repeat(104));
    println!(
        "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>5} {:>5} {:>5} {:>5} {:>5} {:>5} | {:>5.2}s",
        "TOTAL",
        total_tus,
        total_raw,
        total_uniq,
        total_core,
        agg_uniq[0],
        agg_uniq[1],
        agg_uniq[2],
        agg_uniq[3],
        agg_uniq[4],
        agg_uniq[5],
        elapsed_all
    );
    let c03 = agg_uniq[0] + agg_uniq[1] + agg_uniq[2] + agg_uniq[3];
    let c45 = agg_uniq[4] + agg_uniq[5];
    println!(
        "Summary: {} TUs, {} raw -> {} unique ({} core .c), C0..C3={}, C4+C5={} (C4={}, C5={}), threads={}, wall={:.3}s, peak_rss={:.1} MB",
        total_tus, total_raw, total_uniq, total_core, c03, c45, agg_uniq[4], agg_uniq[5], threads, elapsed_all, peak_rss
    );

    let root = JsonValue::obj([
        ("command", JsonValue::str("scan")),
        ("threads", JsonValue::usize(threads)),
        ("elapsed_sec", JsonValue::f64_round(elapsed_all, 4)),
        ("peak_rss_mb", JsonValue::f64_round(peak_rss, 1)),
        ("total_tus", JsonValue::usize(total_tus)),
        ("raw_fn_instances", JsonValue::usize(total_raw)),
        ("unique_functions", JsonValue::usize(total_uniq)),
        ("non_inline_unique", JsonValue::usize(total_core)),
        ("unique_tiers", tier_counts_json(&agg_uniq)),
        ("non_inline_tiers", tier_counts_json(&agg_core)),
        ("libraries", JsonValue::Array(lib_jsons)),
    ]);
    write_json_if_requested(json_out.as_deref(), &root)?;
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// Subcommand 2: `dedup`
// ---------------------------------------------------------------------------

fn cmd_dedup(args: &[String]) -> Result<ExitCode, String> {
    let mut dirs = Vec::new();
    let mut threads = default_threads();
    let mut json_out: Option<PathBuf> = None;
    let mut emit_plan_dir: Option<PathBuf> = None;
    let mut project_override: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--threads" => {
                i += 1;
                let v = args.get(i).ok_or("--threads requires a value")?;
                threads = parse_usize_arg("--threads", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            "--emit-plan" => {
                i += 1;
                let v = args.get(i).ok_or("--emit-plan requires a dir")?;
                emit_plan_dir = Some(PathBuf::from(v));
            }
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a name")?;
                project_override = Some(v.clone());
            }
            other if other.starts_with("--threads=") => {
                threads = parse_usize_arg("--threads", &other[10..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with("--emit-plan=") => {
                emit_plan_dir = Some(PathBuf::from(&other[12..]));
            }
            other if other.starts_with("--project=") => {
                project_override = Some(other[10..].to_string());
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option for `dedup`: {}", other));
            }
            path => dirs.push(PathBuf::from(path)),
        }
        i += 1;
    }
    if dirs.is_empty() {
        return Err("dedup requires at least one <dir> or file path".to_string());
    }

    let t_all = Instant::now();
    let discovered = discover_files(&dirs, project_override.as_deref(), None)?;
    if discovered.is_empty() {
        return Err("no *.c.lean or *.h.lean files found".to_string());
    }
    let by_lib = group_discovered_by_library(discovered);

    println!(
        "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>6} | {:>6} | {:>6}",
        "Library", "TUs", "RawFns", "Unique", "Core.c", "ShInlU", "ShInlR", "Collis", "Bloat", "Saved%"
    );
    println!("{}", "-".repeat(104));

    let mut total_tus = 0usize;
    let mut total_raw = 0usize;
    let mut total_uniq = 0usize;
    let mut total_core = 0usize;
    let mut total_sh_u = 0usize;
    let mut total_sh_r = 0usize;
    let mut total_coll = 0usize;
    let mut lib_jsons = Vec::new();
    let mut plan_paths = Vec::new();

    for (lib_name, files) in by_lib {
        let lib = parse_and_deduplicate_library(lib_name, &files, threads)?;

        let sav_pct = if lib.raw_fn_instances == 0 {
            0.0
        } else {
            100.0 * lib.saved_copies() as f64 / lib.raw_fn_instances as f64
        };
        println!(
            "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>6} | {:>5.2}x | {:>5.1}%",
            lib.library,
            lib.tu_count,
            lib.raw_fn_instances,
            lib.unique_count(),
            lib.non_inline_unique_count(),
            lib.shared_inline_unique(),
            lib.shared_inline_raw_copies(),
            lib.name_collisions.len(),
            lib.bloat_factor(),
            sav_pct
        );

        total_tus += lib.tu_count;
        total_raw += lib.raw_fn_instances;
        total_uniq += lib.unique_count();
        total_core += lib.non_inline_unique_count();
        total_sh_u += lib.shared_inline_unique();
        total_sh_r += lib.shared_inline_raw_copies();
        total_coll += lib.name_collisions.len();

        if let Some(ref pdir) = emit_plan_dir {
            let p = emit_dedup_plan(&lib, pdir)?;
            plan_paths.push(p.display().to_string());
        }
        lib_jsons.push(dedup_library_to_json(&lib, 20));
    }

    let elapsed_all = t_all.elapsed().as_secs_f64();
    let peak_rss = read_self_peak_rss_mb();
    let total_bloat = if total_uniq == 0 {
        1.0
    } else {
        total_raw as f64 / total_uniq as f64
    };
    let total_saved = total_raw.saturating_sub(total_uniq);
    let total_sav_pct = if total_raw == 0 {
        0.0
    } else {
        100.0 * total_saved as f64 / total_raw as f64
    };

    println!("{}", "=".repeat(104));
    println!(
        "{:<14} | {:>4} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>6} | {:>5.2}x | {:>5.1}%",
        "TOTAL",
        total_tus,
        total_raw,
        total_uniq,
        total_core,
        total_sh_u,
        total_sh_r,
        total_coll,
        total_bloat,
        total_sav_pct
    );
    println!(
        "Dedup complete: saved {} copies ({:.2}x reduction), {} distinct-body collisions, threads={}, wall={:.3}s, peak_rss={:.1} MB",
        total_saved, total_bloat, total_coll, threads, elapsed_all, peak_rss
    );

    let root = JsonValue::obj([
        ("command", JsonValue::str("dedup")),
        ("threads", JsonValue::usize(threads)),
        ("elapsed_sec", JsonValue::f64_round(elapsed_all, 4)),
        ("peak_rss_mb", JsonValue::f64_round(peak_rss, 1)),
        ("total_tus", JsonValue::usize(total_tus)),
        ("raw_fn_instances", JsonValue::usize(total_raw)),
        ("unique_functions", JsonValue::usize(total_uniq)),
        ("non_inline_unique", JsonValue::usize(total_core)),
        ("shared_inline_unique", JsonValue::usize(total_sh_u)),
        ("shared_inline_raw_copies", JsonValue::usize(total_sh_r)),
        ("name_collision_groups", JsonValue::usize(total_coll)),
        ("bloat_factor", JsonValue::f64_round(total_bloat, 2)),
        ("saved_copies", JsonValue::usize(total_saved)),
        ("savings_pct", JsonValue::f64_round(total_sav_pct, 2)),
        ("emitted_plans", JsonValue::arr(plan_paths.iter().map(JsonValue::str))),
        ("libraries", JsonValue::Array(lib_jsons)),
    ]);
    write_json_if_requested(json_out.as_deref(), &root)?;
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// Subcommand 3: `dag`
// ---------------------------------------------------------------------------

fn cmd_dag(args: &[String]) -> Result<ExitCode, String> {
    let mut dirs = Vec::new();
    let mut threads = default_threads();
    let mut json_out: Option<PathBuf> = None;
    let mut project_override: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--threads" => {
                i += 1;
                let v = args.get(i).ok_or("--threads requires a value")?;
                threads = parse_usize_arg("--threads", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a name")?;
                project_override = Some(v.clone());
            }
            other if other.starts_with("--threads=") => {
                threads = parse_usize_arg("--threads", &other[10..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with("--project=") => {
                project_override = Some(other[10..].to_string());
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option for `dag`: {}", other));
            }
            path => dirs.push(PathBuf::from(path)),
        }
        i += 1;
    }
    if dirs.is_empty() {
        return Err("dag requires at least one <dir> or file path".to_string());
    }

    let t_all = Instant::now();
    let discovered = discover_files(&dirs, project_override.as_deref(), None)?;
    if discovered.is_empty() {
        return Err("no *.c.lean or *.h.lean files found".to_string());
    }
    let by_lib = group_discovered_by_library(discovered);

    println!(
        "{:<14} | {:>6} | {:>7} | {:>6} | {:>6} | {:>6} | {:>6} | {:>7} | {:>6}",
        "Library", "Nodes", "Edges", "SCCs", "RecSCC", "MaxSCC", "MaxWav", "Wave0", "Time"
    );
    println!("{}", "-".repeat(92));

    let mut total_nodes = 0usize;
    let mut total_edges = 0usize;
    let mut total_sccs = 0usize;
    let mut total_rec_sccs = 0usize;
    let mut global_max_wave = 0usize;
    let mut global_wave_agg: BTreeMap<usize, (usize, usize, [usize; 6])> = BTreeMap::new();
    let mut lib_jsons = Vec::new();

    for (lib_name, files) in by_lib {
        let res = analyze_one_library(lib_name, &files, threads)?;
        let waves = summarize_waves(&res.analyses);
        let wave0 = waves.first().filter(|w| w.wave == 0).map(|w| w.total_fns).unwrap_or(0);
        let max_scc = res.dag.sccs.iter().map(Vec::len).max().unwrap_or(0);

        println!(
            "{:<14} | {:>6} | {:>7} | {:>6} | {:>6} | {:>6} | {:>6} | {:>7} | {:>5.2}s",
            res.dedup.library,
            res.dag.node_count,
            res.dag.edge_count,
            res.dag.sccs.len(),
            res.dag.recursive_sccs.len(),
            max_scc,
            res.dag.max_wave,
            wave0,
            res.elapsed_sec
        );

        total_nodes += res.dag.node_count;
        total_edges += res.dag.edge_count;
        total_sccs += res.dag.sccs.len();
        total_rec_sccs += res.dag.recursive_sccs.len();
        global_max_wave = global_max_wave.max(res.dag.max_wave);
        for w in &waves {
            let e = global_wave_agg.entry(w.wave).or_insert((0, 0, [0; 6]));
            e.0 += w.total_fns;
            e.1 += w.recursive_fns;
            for k in 0..6 {
                e.2[k] += w.tier_counts[k];
            }
        }

        lib_jsons.push(dag_library_to_json(&res.dedup, &res.dag, &res.analyses));
    }

    let elapsed_all = t_all.elapsed().as_secs_f64();
    let peak_rss = read_self_peak_rss_mb();

    println!("{}", "=".repeat(92));
    println!(
        "Total: {} nodes, {} edges, {} SCCs ({} recursive), max_wave={}, wall={:.3}s, peak_rss={:.1} MB\n",
        total_nodes, total_edges, total_sccs, total_rec_sccs, global_max_wave, elapsed_all, peak_rss
    );

    println!("Aggregate Bottom-Up Wave Breakdown (Waves 0..10 + tail):");
    println!(
        "{:<8} | {:>7} | {:>6} | {:>5} {:>5} {:>5} {:>5} {:>6} {:>6}",
        "Wave", "Fns", "RecFn", "C0", "C1", "C2", "C3", "C4", "C5"
    );
    println!("{}", "-".repeat(74));
    let mut agg_waves_json = Vec::new();
    for (&w, &(tot, rec, tc)) in &global_wave_agg {
        if w <= 10 {
            println!(
                "Wave {:<3} | {:>7} | {:>6} | {:>5} {:>5} {:>5} {:>5} {:>6} {:>6}",
                w, tot, rec, tc[0], tc[1], tc[2], tc[3], tc[4], tc[5]
            );
        }
        agg_waves_json.push(JsonValue::obj([
            ("wave", JsonValue::usize(w)),
            ("total_fns", JsonValue::usize(tot)),
            ("recursive_fns", JsonValue::usize(rec)),
            ("tiers", tier_counts_json(&tc)),
        ]));
    }
    if global_max_wave > 10 {
        let mut tail_tot = 0usize;
        let mut tail_rec = 0usize;
        let mut tail_tc = [0usize; 6];
        for (&w, &(tot, rec, tc)) in &global_wave_agg {
            if w > 10 {
                tail_tot += tot;
                tail_rec += rec;
                for k in 0..6 {
                    tail_tc[k] += tc[k];
                }
            }
        }
        println!(
            "Wave 11+ | {:>7} | {:>6} | {:>5} {:>5} {:>5} {:>5} {:>6} {:>6}",
            tail_tot, tail_rec, tail_tc[0], tail_tc[1], tail_tc[2], tail_tc[3], tail_tc[4], tail_tc[5]
        );
    }

    let root = JsonValue::obj([
        ("command", JsonValue::str("dag")),
        ("threads", JsonValue::usize(threads)),
        ("elapsed_sec", JsonValue::f64_round(elapsed_all, 4)),
        ("peak_rss_mb", JsonValue::f64_round(peak_rss, 1)),
        ("total_nodes", JsonValue::usize(total_nodes)),
        ("total_edges", JsonValue::usize(total_edges)),
        ("total_sccs", JsonValue::usize(total_sccs)),
        ("total_recursive_sccs", JsonValue::usize(total_rec_sccs)),
        ("max_wave_depth", JsonValue::usize(global_max_wave)),
        ("aggregate_waves", JsonValue::Array(agg_waves_json)),
        ("libraries", JsonValue::Array(lib_jsons)),
    ]);
    write_json_if_requested(json_out.as_deref(), &root)?;
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// Subcommand 4: `synth`
// ---------------------------------------------------------------------------

fn cmd_synth(args: &[String]) -> Result<ExitCode, String> {
    let mut dirs = Vec::new();
    let mut out_dir: Option<PathBuf> = None;
    let mut engine = "pcm".to_string();
    let mut project_override: Option<String> = None;
    let mut module_prefix: Option<String> = None;
    let mut mode = SynthMode::PerFn;
    let mut threads = default_threads();
    let mut json_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--out" => {
                i += 1;
                let v = args.get(i).ok_or("--out requires a directory path")?;
                out_dir = Some(PathBuf::from(v));
            }
            "--engine" => {
                i += 1;
                let v = args.get(i).ok_or("--engine requires a value")?;
                engine = v.clone();
            }
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a name")?;
                project_override = Some(v.clone());
            }
            "--module-prefix" => {
                i += 1;
                let v = args.get(i).ok_or("--module-prefix requires a module path")?;
                module_prefix = Some(v.clone());
            }
            "--mode" => {
                i += 1;
                let v = args.get(i).ok_or("--mode requires per-fn or per-unit")?;
                mode = match v.as_str() {
                    "per-fn" => SynthMode::PerFn,
                    "per-unit" => SynthMode::PerUnit,
                    _ => return Err(format!("invalid --mode `{}` (expected per-fn or per-unit)", v)),
                };
            }
            "--threads" => {
                i += 1;
                let v = args.get(i).ok_or("--threads requires a value")?;
                threads = parse_usize_arg("--threads", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            other if other.starts_with("--out=") => out_dir = Some(PathBuf::from(&other[6..])),
            other if other.starts_with("--engine=") => engine = other[9..].to_string(),
            other if other.starts_with("--project=") => project_override = Some(other[10..].to_string()),
            other if other.starts_with("--module-prefix=") => {
                module_prefix = Some(other[16..].to_string())
            }
            other if other.starts_with("--mode=") => {
                mode = match &other[7..] {
                    "per-fn" => SynthMode::PerFn,
                    "per-unit" => SynthMode::PerUnit,
                    x => return Err(format!("invalid --mode `{}`", x)),
                };
            }
            other if other.starts_with("--threads=") => {
                threads = parse_usize_arg("--threads", &other[10..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option for `synth`: {}", other));
            }
            path => dirs.push(PathBuf::from(path)),
        }
        i += 1;
    }

    if dirs.is_empty() {
        return Err("synth requires at least one <dir> or file path".to_string());
    }
    let out_dir = out_dir.ok_or("synth requires --out <out_dir>")?;
    if engine != "pcm" {
        return Err(format!("unsupported --engine `{}` (supported: pcm)", engine));
    }

    let t_all = Instant::now();
    let discovered = discover_files(&dirs, project_override.as_deref(), module_prefix.as_deref())?;
    if discovered.is_empty() {
        return Err("no *.c.lean or *.h.lean files found".to_string());
    }
    let by_lib = group_discovered_by_library(discovered);
    let multi_lib = by_lib.len() > 1;
    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {}", out_dir.display(), e))?;

    println!(
        "{:<14} | {:>7} | {:>6} | {:>6} | {:>5} | {:>5} | {:>5} | {:>6} | {:>6}",
        "Project", "Unique", "C0..C3", "Synth", "C0Syn", "C1Syn", "C2Syn", "Files", "Time"
    );
    println!("{}", "-".repeat(86));

    let mut total_uniq = 0usize;
    let mut total_c03 = 0usize;
    let mut total_synth = 0usize;
    let mut total_by_tier = [0usize; 6];
    let mut total_files = 0usize;
    let mut agg_patterns: BTreeMap<String, usize> = BTreeMap::new();
    let mut lib_reports: Vec<SynthLibraryReport> = Vec::new();

    for (lib_name, files) in by_lib {
        let lib_t0 = Instant::now();
        let analyzed = analyze_one_library(lib_name.clone(), &files, threads)?;
        let lib_out = if multi_lib {
            out_dir.join(&lib_name)
        } else {
            out_dir.clone()
        };
        let rep = synthesize_library(&analyzed.dedup, &analyzed.analyses, &lib_out, mode, threads)?;
        let lib_elapsed = lib_t0.elapsed().as_secs_f64();

        println!(
            "{:<14} | {:>7} | {:>6} | {:>6} | {:>5} | {:>5} | {:>5} | {:>6} | {:>5.2}s",
            rep.library,
            rep.total_unique_fns,
            rep.c0_to_c3_fns,
            rep.synthesized_total,
            rep.synthesized_by_tier[Tier::C0 as usize],
            rep.synthesized_by_tier[Tier::C1 as usize],
            rep.synthesized_by_tier[Tier::C2 as usize],
            rep.generated_files.len(),
            lib_elapsed
        );

        total_uniq += rep.total_unique_fns;
        total_c03 += rep.c0_to_c3_fns;
        total_synth += rep.synthesized_total;
        total_files += rep.generated_files.len();
        for k in 0..6 {
            total_by_tier[k] += rep.synthesized_by_tier[k];
        }
        for (p, &cnt) in &rep.patterns {
            *agg_patterns.entry(p.clone()).or_insert(0) += cnt;
        }
        lib_reports.push(rep);
    }

    let elapsed_all = t_all.elapsed().as_secs_f64();
    let peak_rss = read_self_peak_rss_mb();

    println!("{}", "=".repeat(86));
    println!(
        "{:<14} | {:>7} | {:>6} | {:>6} | {:>5} | {:>5} | {:>5} | {:>6} | {:>5.2}s",
        "TOTAL",
        total_uniq,
        total_c03,
        total_synth,
        total_by_tier[Tier::C0 as usize],
        total_by_tier[Tier::C1 as usize],
        total_by_tier[Tier::C2 as usize],
        total_files,
        elapsed_all
    );
    let pct = if total_c03 == 0 {
        0.0
    } else {
        100.0 * total_synth as f64 / total_c03 as f64
    };
    println!(
        "Synthesized {}/{} C0..C3 ({:.1}%) into {} Lean files in {} (wall={:.3}s, peak_rss={:.1} MB)",
        total_synth,
        total_c03,
        pct,
        total_files,
        out_dir.display(),
        elapsed_all,
        peak_rss
    );

    let summary_json = JsonValue::obj([
        ("command", JsonValue::str("synth")),
        ("engine", JsonValue::str(&engine)),
        ("threads", JsonValue::usize(threads)),
        ("out_dir", JsonValue::str(out_dir.display().to_string())),
        ("elapsed_sec", JsonValue::f64_round(elapsed_all, 4)),
        ("peak_rss_mb", JsonValue::f64_round(peak_rss, 1)),
        ("total_unique_functions", JsonValue::usize(total_uniq)),
        ("c0_to_c3_functions", JsonValue::usize(total_c03)),
        ("synthesized_total", JsonValue::usize(total_synth)),
        ("generated_files_total", JsonValue::usize(total_files)),
        (
            "synthesized_by_tier",
            JsonValue::obj(
                Tier::ALL
                    .iter()
                    .map(|t| (t.short_name(), JsonValue::usize(total_by_tier[*t as usize]))),
            ),
        ),
        (
            "patterns",
            JsonValue::obj(agg_patterns.iter().map(|(k, &v)| (k.as_str(), JsonValue::usize(v)))),
        ),
        (
            "projects",
            JsonValue::arr(lib_reports.iter().map(|r| {
                JsonValue::obj([
                    ("project", JsonValue::str(&r.library)),
                    ("unique_functions", JsonValue::usize(r.total_unique_fns)),
                    ("c0_to_c3_functions", JsonValue::usize(r.c0_to_c3_fns)),
                    ("synthesized_total", JsonValue::usize(r.synthesized_total)),
                    ("generated_files", JsonValue::usize(r.generated_files.len())),
                    ("manifest", JsonValue::str(r.manifest_path.display().to_string())),
                ])
            })),
        ),
    ]);

    if multi_lib {
        let top_manifest = out_dir.join("manifest.json");
        fs::write(&top_manifest, to_pretty_string(&summary_json))
            .map_err(|e| format!("failed to write {}: {}", top_manifest.display(), e))?;
    }
    write_json_if_requested(json_out.as_deref(), &summary_json)?;
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// Subcommand 5: `verify`
// ---------------------------------------------------------------------------

fn cmd_verify(args: &[String]) -> Result<ExitCode, String> {
    let mut target_dir: Option<PathBuf> = None;
    let mut lean_cwd: Option<PathBuf> = None;
    let mut jobs = 2usize;
    let mut max_rss_mb = 4096.0f64;
    let mut timeout_s = 120u64;
    let mut json_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--lean-cwd" => {
                i += 1;
                let v = args.get(i).ok_or("--lean-cwd requires a repository path")?;
                lean_cwd = Some(PathBuf::from(v));
            }
            "--jobs" => {
                i += 1;
                let v = args.get(i).ok_or("--jobs requires a positive integer")?;
                jobs = parse_usize_arg("--jobs", v)?;
            }
            "--max-rss-mb" => {
                i += 1;
                let v = args.get(i).ok_or("--max-rss-mb requires a number")?;
                max_rss_mb = parse_f64_arg("--max-rss-mb", v)?;
            }
            "--timeout-s" => {
                i += 1;
                let v = args.get(i).ok_or("--timeout-s requires a positive integer")?;
                timeout_s = parse_u64_arg("--timeout-s", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            other if other.starts_with("--lean-cwd=") => {
                lean_cwd = Some(PathBuf::from(&other[11..]));
            }
            other if other.starts_with("--jobs=") => {
                jobs = parse_usize_arg("--jobs", &other[7..])?;
            }
            other if other.starts_with("--max-rss-mb=") => {
                max_rss_mb = parse_f64_arg("--max-rss-mb", &other[13..])?;
            }
            other if other.starts_with("--timeout-s=") => {
                timeout_s = parse_u64_arg("--timeout-s", &other[12..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option for `verify`: {}", other));
            }
            path => {
                if target_dir.is_some() {
                    return Err(format!("unexpected extra positional arg `{}`", path));
                }
                target_dir = Some(PathBuf::from(path));
            }
        }
        i += 1;
    }

    let target = target_dir.ok_or("verify requires a <dir> or <file> argument")?;
    let cwd = lean_cwd.ok_or("verify requires --lean-cwd <repo>")?;
    if !cwd.is_dir() {
        return Err(format!("--lean-cwd is not a directory: {}", cwd.display()));
    }

    let summary = verify_directory(&target, &cwd, jobs, max_rss_mb, timeout_s)?;

    for r in &summary.results {
        let name = r
            .file
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("file");
        let parent = r
            .file
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            .unwrap_or("");
        println!(
            "[{:<7}] {:<12} {:<44} {:>6.2}s  rss={:>6.1}MB",
            r.status.as_str().to_uppercase(),
            parent,
            name,
            r.elapsed_sec,
            r.peak_rss_mb
        );
        if r.status != verify::VerifyStatus::Pass && !r.diagnostic.is_empty() {
            let first = r.diagnostic.lines().next().unwrap_or("");
            println!("          -> {}", first);
        }
    }

    println!("{}", "=".repeat(86));
    println!(
        "Verify summary: total={}, pass={}, fail={}, timeout={}, oom={}, soundness={}, wall={:.2}s, peak_child_rss={:.1} MB",
        summary.total,
        summary.passed,
        summary.failed,
        summary.timed_out,
        summary.oom,
        summary.soundness_violations,
        summary.wall_sec,
        summary.peak_rss_mb
    );

    let report_json = verify_summary_to_json(&summary);
    write_json_if_requested(json_out.as_deref(), &report_json)?;

    if summary.soundness_violations > 0 {
        Ok(ExitCode::from(2))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

// ---------------------------------------------------------------------------
// Subcommand 6: `harvest`
// ---------------------------------------------------------------------------

fn parse_bool_flag(flag: &str, val: &str) -> Result<bool, String> {
    match val {
        "true" | "1" | "yes" => Ok(true),
        "false" | "0" | "no" => Ok(false),
        _ => Err(format!("invalid boolean for {}: `{}`", flag, val)),
    }
}

fn cmd_harvest(args: &[String]) -> Result<ExitCode, String> {
    let mut project: Option<String> = None;
    let mut max_fns: Option<usize> = None;
    let mut max_tus: Option<usize> = None;
    let mut dry_run = false;
    let mut verify_cmd: Option<String> = None;
    let mut public_only = true;
    let mut repo_root: Option<PathBuf> = None;
    let mut threads = default_threads();
    let mut json_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a project name")?;
                project = Some(v.clone());
            }
            "--max-fns" => {
                i += 1;
                let v = args.get(i).ok_or("--max-fns requires a positive integer")?;
                max_fns = Some(parse_usize_arg("--max-fns", v)?);
            }
            "--max-tus" => {
                i += 1;
                let v = args.get(i).ok_or("--max-tus requires a positive integer")?;
                max_tus = Some(parse_usize_arg("--max-tus", v)?);
            }
            "--dry-run" => {
                dry_run = true;
            }
            "--verify-cmd" => {
                i += 1;
                let v = args.get(i).ok_or("--verify-cmd requires a shell command")?;
                verify_cmd = Some(v.clone());
            }
            "--public-only" => {
                public_only = true;
            }
            "--no-public-only" => {
                public_only = false;
            }
            "--root" => {
                i += 1;
                let v = args.get(i).ok_or("--root requires a directory path")?;
                repo_root = Some(PathBuf::from(v));
            }
            "--threads" => {
                i += 1;
                let v = args.get(i).ok_or("--threads requires a value")?;
                threads = parse_usize_arg("--threads", v)?;
            }
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            other if other.starts_with("--project=") => {
                project = Some(other[10..].to_string());
            }
            other if other.starts_with("--max-fns=") => {
                max_fns = Some(parse_usize_arg("--max-fns", &other[10..])?);
            }
            other if other.starts_with("--max-tus=") => {
                max_tus = Some(parse_usize_arg("--max-tus", &other[10..])?);
            }
            other if other.starts_with("--verify-cmd=") => {
                verify_cmd = Some(other[13..].to_string());
            }
            other if other.starts_with("--public-only=") => {
                public_only = parse_bool_flag("--public-only", &other[14..])?;
            }
            other if other.starts_with("--root=") => {
                repo_root = Some(PathBuf::from(&other[7..]));
            }
            other if other.starts_with("--threads=") => {
                threads = parse_usize_arg("--threads", &other[10..])?;
            }
            other if other.starts_with("--json=") => {
                json_out = Some(PathBuf::from(&other[7..]));
            }
            other => {
                return Err(format!("unknown option for `harvest`: {}", other));
            }
        }
        i += 1;
    }

    let project = project.ok_or("harvest requires --project <Name>")?;
    let root = match repo_root {
        Some(r) => r,
        None => std::env::current_dir()
            .map_err(|e| format!("failed to determine current directory: {}", e))?,
    };

    let cfg = HarvestConfig {
        project,
        repo_root: root,
        max_fns,
        max_tus,
        dry_run,
        verify_cmd,
        public_only,
        threads,
    };
    let outcome = run_harvest(&cfg)?;
    let peak_rss = read_self_peak_rss_mb();

    println!(
        "Harvest [{}]{}: initial_public={}, verified_public={}, helpers={}, pruned={}, skipped_tus={}, rounds={}, exclusions_removed={}, wall={:.2}s, peak_rss={:.1} MB",
        outcome.project,
        if outcome.dry_run { " DRY-RUN" } else { "" },
        outcome.initial_public_candidates,
        outcome.verified_public_fns.len(),
        outcome.verified_helper_fns.len(),
        outcome.pruned_fns.len(),
        outcome.skipped_tus.len(),
        outcome.rounds,
        outcome.exclusions_removed.len(),
        outcome.elapsed_sec,
        peak_rss
    );
    if !outcome.verified_public_fns.is_empty() {
        println!(
            "  {} public functions: {}",
            if outcome.dry_run { "Planned" } else { "Verified" },
            outcome.verified_public_fns.join(", ")
        );
    }
    if !outcome.pruned_fns.is_empty() {
        println!("  Pruned ({}):", outcome.pruned_fns.len());
        for (f, r) in &outcome.pruned_fns {
            println!("    - {}: {}", f, r);
        }
    }

    let report_json = harvest_outcome_to_json(&outcome);
    write_json_if_requested(json_out.as_deref(), &report_json)?;
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// Entrypoint
// ---------------------------------------------------------------------------

fn run_cli(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }
    match args[0].as_str() {
        "scan" => cmd_scan(&args[1..]),
        "dedup" => cmd_dedup(&args[1..]),
        "dag" => cmd_dag(&args[1..]),
        "synth" => cmd_synth(&args[1..]),
        "verify" => cmd_verify(&args[1..]),
        "harvest" => cmd_harvest(&args[1..]),
        "segments" => segments::cmd_segments(&args[1..]),
        other => Err(format!("unknown subcommand `{}` (try --help)", other)),
    }
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    match run_cli(args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {}", msg);
            ExitCode::from(2)
        }
    }
}

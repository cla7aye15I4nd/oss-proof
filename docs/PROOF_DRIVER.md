# `oss-proof proof-driver`: scanning, scheduling, synthesis and checking of function proofs

`oss-proof proof-driver` is a subcommand of the Rust tool in [`tools/`](../tools/Cargo.toml) ([`tools/src/proof_driver/`](../tools/src/proof_driver/mod.rs)). It uses only the Rust standard library. It reads the `Code/` files of the projects under `lean/projects/`, removes duplicate header functions, orders the functions by their call graph, writes `SepLogic.PCM` proof modules for the function shapes it recognises, and runs Lean on them. A module it writes is a candidate: it counts as a proof only once it is under a project's `Proof/` and the gates of [ARCHITECTURE.md](ARCHITECTURE.md#5-the-checks) pass. This document gives no measurements; each command below prints its own counts (`--json` writes them to a file).

## Architecture

| Module | Role |
| --- | --- |
| [`tools/src/proof_driver/parser.rs`](../tools/src/proof_driver/parser.rs) | Byte-slice C-in-Lean lexer and parser for `c_fn`, `c_struct`, `c_union`, `c_typedef`, `c_enum`, `c_var`, `c_define_const`, and contracts |
| [`tools/src/proof_driver/dedup.rs`](../tools/src/proof_driver/dedup.rs) | Canonical FNV-1a deduplication of repeated header `static inline` functions (`--emit-plan` generates canonical `.h.lean` hoist plans + JSON/Markdown reports) |
| [`tools/src/proof_driver/dag.rs`](../tools/src/proof_driver/dag.rs) | Iterative Tarjan strongly-connected component (SCC) decomposition and bottom-up topological wave scheduling |
| [`tools/src/proof_driver/classify.rs`](../tools/src/proof_driver/classify.rs) | Bottom-up C0–C5 complexity classification (pure leaves, accessors, wrappers, simple loops, hard/pointer-heavy, external/OS/variadic) |
| [`tools/src/proof_driver/synth.rs`](../tools/src/proof_driver/synth.rs) | Zero-`sorry` `SepLogic.PCM.AutoPCM` specification and proof synthesizer (`c0_*_pcm`, M8 `CStrVal`, `c1_global_*_pcm`, arbitrary-offset partial-struct `c1_struct_*_pcm`, `OptStruct`, scalar-pointer deref) with cycle-safe typedef resolution |
| [`tools/src/proof_driver/verify.rs`](../tools/src/proof_driver/verify.rs) | Bounded-concurrency, Linux `/proc/<pid>/status` VmRSS-guarded `lake env lean -DwarningAsError=true` runner with pre-flight `sorry`/`admit`/`axiom` soundness checks |
| [`tools/src/proof_driver/harvest.rs`](../tools/src/proof_driver/harvest.rs) | `harvest`: for one project, writes contracts onto uncontracted exported `c_fn` declarations, generates `Proof/AutoHarvest.lean`, runs Lean, and reverts the functions that fail |
| [`tools/src/proof_driver/segments.rs`](../tools/src/proof_driver/segments.rs) | Ledger of `pcm_big` / `pcm_seg` runs: reads the `PCM_STATS` / `PCM_STUCK` / `PCM_JOIN_SKIPPED` lines of Lean's output and reports, per theorem, whether the body is closed, how many branches were joined, and where each open goal stands |
| [`tools/src/proof_driver/json.rs`](../tools/src/proof_driver/json.rs) | Minimal pure-`std` JSON serializer and parser |
| [`tools/src/proof_driver/mod.rs`](../tools/src/proof_driver/mod.rs) | CLI front-end (`scan`, `dedup`, `dag`, `synth`, `verify`, `harvest`, `segments`) |
| [`tools/src/proof_driver/tests.rs`](../tools/src/proof_driver/tests.rs) | Unit test suite (lexer, parser, dedup, Tarjan SCC, C0–C5 classification, synthesis patterns, soundness guard, function-pointer/cyclic typedef termination) |

## Build & CLI Usage

```bash
# Run unit tests (zero warnings)
RUSTFLAGS="-D warnings" cargo test --manifest-path tools/Cargo.toml

# Build release binary (offline, zero external crates)
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml

BIN="tools/target/release/oss-proof proof-driver"

# 1. Scan & classify C0–C5
$BIN scan lean/projects --threads 8 --json /tmp/scan.json

# 2. Deduplicate header static inline bloat & emit canonical hoist plan
$BIN dedup lean/projects --threads 8 --emit-plan /tmp/dedup_plan --json /tmp/dedup.json

# 3. Build call graph, Tarjan SCCs, and bottom-up proving waves
$BIN dag lean/projects --threads 8 --json /tmp/dag.json

# 4. Synthesize standalone SepLogic.PCM proofs
$BIN synth lean/projects --out /tmp/auto_pcm --engine pcm --threads 8 --json /tmp/synth.json

# 5. Kernel-verify synthesized Lean files under bounded RSS & -DwarningAsError=true
$BIN verify /tmp/auto_pcm --lean-cwd . --jobs 2 --max-rss-mb 3500 --timeout-s 120 --json /tmp/verify.json

# 6. Ledger of large-body proofs (`pcm_big` / `pcm_seg`): one row per theorem, open goals listed
lake env lean -Dweak.pcm.big.trace=true lean/framework/SepLogic/PCM/SegmentTests.lean \
  | $BIN segments - --json /tmp/segments.json
```

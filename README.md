# oss-proof (`c-proof`)

A **Lake-centric** Lean 4 formal memory-safety verification and executable differential-testing framework for real, unmodified C programs — built strictly in **Lean 4** + **pure-`std` Rust** (zero external Rust crates, zero Python/shell/Make glue).

**Mission:** Use Lean 4 formal verification and bit-exact executable C2y semantics as a verification footprint to prove memory safety of real C codebases (starting with `curl` CLI and its dependencies on Linux x86-64 no-asm) and uncover genuine Release-mode memory-safety bugs reachable through the `curl` CLI.

## Documentation Map

| File | Single Source of Truth For |
|---|---|
| [docs/PLAN.md](docs/PLAN.md) | Current target, live status scorecard, 4-phase roadmap (including musl-C TCB slimming & full-stack `curl`) |
| [docs/SEMANTICS.md](docs/SEMANTICS.md) | Unified `.olean` IR pipeline (`CoreLoader`), `Semantics.step` + `Libc.call`, and 3-tier TCB audit |
| [docs/UB-STANDARD.md](docs/UB-STANDARD.md) | Normative C2y undefined-behaviour rule table (what `ContractSafety` guarantees) |
| [projects/curl/PROFILE0.md](projects/curl/PROFILE0.md) | `curl` build configs (`project.cfg` & `curl-full.cfg`), symbol inventory, and `main` contract |
| [AGENTS.md](AGENTS.md) | Agent & contributor rules, opaque import barrier, watchdog build protocol, upstream bug policy |

## Architecture (Single Source of Truth)

```text
C source ─► oss-proof c2lean (Compiler TCB)
              │
              ▼  emits `core_tu` modules directly under `lean/Projects/<P>/Code/`
      Core.TranslationUnit (.olean, kernel-typechecked via `CoreLoader`)
              │
       ┌──────┴───────────────────────────────┐
       ▼                                      ▼
  Execution (Testing)                    Formal Proofs
  `Tests.Run` / `Tests.IoOracle`         `Logic/Interface` (0 TCB, opaque barrier)
  + `os_bridge.rs` Linux syscall proxy   → `Logic/Soundness` (`StepRel`/`LibcRel`)
  → runs `Semantics.step` + `Libc.call`  → `Spec.ContractSafety` (0 sorry, std axioms)
```

- **One IR (`.olean`)**: Execution (`oss-proof diff-curl --module Curl.Code.All`) and proofs (`Curl.Proof` / `Curl.FinalTheorem`) load the **exact same** kernel-checked `Core.TranslationUnit` `.olean` definitions under `lean/Projects/<P>/Code/`.
- **One Semantics**: Total executable `Semantics.step` + `Libc.call`, with no policy switches and no second interpreter.
- **3-Tier TCB** (audited by `lake test`):
  - **Kernel TCB** (`Core/` + `Semantics/` + `Spec/`): **2,063 / 5,000 LOC** (hard cap).
  - **Compiler TCB** (`tools/src/c2lean/*.rs`): **7,968 LOC**.
  - **Libc TCB** (`lean/Libc*.lean`): **11,185 LOC** (416 externals; planned reduction to ~2,000 LOC via compiled musl C).

## Quick Start

Build the pure-`std` Rust CLI once, then run all heavy Lean commands sequentially under `oss-proof watchdog` (enforces process-tree `VmRSS + VmSwap`, host `MemAvailable` floor, and timeouts without `systemd-run`):

```bash
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2

./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build DemoCli
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build Curl
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test
```

### Differential Testing & Whole-Stack Commands

```bash
# Extended corpus (local + Cerberus + PNVI + TCC + GCC C-Torture when cloned into build/cerberus)
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake test -- diff --only corpus

# Translate all 236 standalone curl TUs into lean/Projects/Curl/Code/All/ and compile .olean
./tools/target/release/oss-proof diff --only projects --project projects/curl/curl-full.cfg
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CurlAll

# Run upstream curl CLI tests directly on Curl.Code.All .olean via Semantics.step
./tools/target/release/oss-proof diff-curl --module Curl.Code.All --tests "1 to 20" --verbose

# Whole-stack CLI reachability, footprint ledger, and Core-IR hazard scan
./tools/target/release/oss-proof footprint --help
```

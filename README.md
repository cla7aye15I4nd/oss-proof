# oss-proof (`c-proof`)

Formal memory-safety verification and executable differential testing of the **`curl` CLI** — written in **Lean 4** and **pure-`std` Rust** only (zero external Rust crates, zero Python/shell/Make glue).

**Goal.** A machine-checked theorem (`Curl.safety` in [lean/Curl/Contract.lean](lean/Curl/Contract.lean)) proving that the `curl` command-line tool never runs into undefined behaviour — for every input, environment, signal timing and thread schedule — over one fixed, executable C2y semantics; and, along the way, real memory-safety bugs reproducible through the `curl` CLI.

---

## Quick Start

### 1. Build & run the pinned static musl `curl` binary (one Dockerfile, commit + patch)

```bash
docker build --target curl-bin -t oss-proof-curl .
docker run --rm oss-proof-curl -V
```

Every upstream source (`curl`, `mbedTLS`, `zlib`, `libpsl`, `musl` + [projects/musl/musl-ub.patch](projects/musl/musl-ub.patch)) is pinned by commit in the root [Dockerfile](Dockerfile) — HTTP/1 (`http`, `https`, `file`), threaded resolver, pure C (no assembly / no SIMD).

### 2. Inspect the contract, proofs, and TCB status

```bash
# 1. Build the pure-std Rust CLI (c2lean translator, diff runners, watchdog)
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2

# 2. Check the live verification dashboard (contract, TCB sizes, standard-axiom audit)
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake exe cproof status
```

### 3. Read the public entry contract ([lean/Curl/Contract.lean](lean/Curl/Contract.lean))

Only `src/tool_main.c:main` carries a public contract (defined in [lean/Curl/Code.lean](lean/Curl/Code.lean) using the zero-TCB `c_contract` notation in [TCB/Core/Notation.lean](TCB/Core/Notation.lean)):

```lean
c_contract "main" (argc : int, argv : char**) -> int
  requires argc >= 0 && posix_argv(argc, argv)
  ensures  no_ub
```

- **Front-door theorem:** [lean/Curl/Contract.lean](lean/Curl/Contract.lean) (`Curl.safety`, 53 LOC)
- **Non-vacuity witnesses:** [lean/Curl/NonVacuity.lean](lean/Curl/NonVacuity.lean) (`safety_nonvacuous`, `contract_pre_satisfiable`)
- **All trusted code in one folder:** [TCB/](TCB/README.md) — everything outside `TCB/` is **0 TCB** and kernel-checked by Lean 4.

---

## Status (2026-12-10)

| | |
|---|---|
| **Default branch** | `main` (CI runs on `main`) |
| **Semantics** | One total, executable `Semantics.step` + `Libc.call` ([TCB/Semantics/](TCB/Semantics/), [TCB/Libc/](TCB/Libc/)); asynchronous signals modelled; threads next |
| **Trusted base (`TCB/`)**, measured by `lake test` | Kernel (`Core` + `Semantics` + `Spec`) **2,063 / 5,000 LOC** · C-to-IR translator (`TCB/c2lean`) **9,532 LOC** · libc/syscall model (`TCB/Libc`) **2,500 LOC** |
| **libc** | **236** musl translation units (`lean/Musl/All/`) run as ordinary compiled C on the semantics (0 TCB) |
| **Program logic & Proofs** | Iris separation logic (`lean/Logic/`, 7,370 LOC, **990 declarations**) + `Curl.safety` (`lean/Curl/IrisProof/`, 1,353 LOC, **592 declarations**): **5 TUs / 18 functions** proved (`tool_main`, `tool_stderr`, `timediff`, `strcopy`, all 12 non-variadic `dynbuf` functions in ~260 proof lines), 4 unlinked `main` callees assumed; **0 `sorry`**, standard axioms only |
| **Tests** | **84/84** Rust unit tests · **80/80** semantic litmus tests · **99/99** local C tests (`tests/*.c`) and **1,348** external corpus programs (**1,447 / 1,617** total) agreeing with Clang, **0 mismatches**, **0 missed UB** · `curl` test suite on curl-core (**893** pass, 16 known gaps, 8 CI shards) and `curl-full` (16 CI shards) |
| **Next** | Scale Iris proofs across `curl-core` under a strict 1:1–1:2 proof-to-C LoC budget; add threads to `TCB/Semantics` (Phase 1); close the 16 curl-core test gaps and HTTPS ([docs/PLAN.md](docs/PLAN.md) §5) |

---

## Architecture & Repository Layout

```text
C source ──► TCB/c2lean  (trusted: pure-std Rust Clang-AST → Core-IR translator)
                │  one `core_tu` Lean module per C file under lean/Curl/Code/
                ▼
      Core.TranslationUnit constants in .olean  (checked by Lean 4 kernel)
                │
      ┌─────────┴────────────────────────────────┐
      ▼                                          ▼
 Execution (tests)                         Proofs (0 TCB)
 lean/Tests/{Run,IoOracle}                 lean/Logic/     (Iris separation logic + Auto)
 iterate TCB/Semantics + TCB/Libc          lean/Curl/IrisProof/  (fnHolds specs & proofs)
 (trusted: TCB/Semantics, TCB/Libc)        TCB/Spec/ContractSafety (trusted statement)
```

| Path | Trust | Content |
|---|---|---|
| [`TCB/`](TCB/README.md) | **Trusted** | **All** trusted code in one directory: `Core/`, `CoreLoader/`, `Semantics/`, `Spec/`, `Libc/`, `c2lean/` |
| [`Dockerfile`](Dockerfile) | Ref only | Multi-stage commit+patch build: `--target curl-bin` (static musl `curl`) & default `export` (IR + tests bundle) |
| [`lean/Curl/Contract.lean`](lean/Curl/Contract.lean) | 0 TCB | Front-door contract & top-level theorem `Curl.safety` |
| [`lean/Curl/Code.lean`](lean/Curl/Code.lean), `Code/` | 0 TCB | Public `c_contract` entry & mechanically translated C translation units |
| [`lean/Curl/IrisProof/`](lean/Curl/IrisProof/) | 0 TCB | Iris separation-logic function specifications (`fnHolds`) & proofs |
| [`lean/Curl/NonVacuity.lean`](lean/Curl/NonVacuity.lean) | 0 TCB | Unconditional non-vacuity & precondition satisfiability witnesses |
| [`lean/Curl/Math/`](lean/Curl/Math/) | 0 TCB | Pure mathematical models & invariants (0 imports from C/Semantics/Logic) |
| [`lean/Logic/`](lean/Logic/) | 0 TCB | Iris-based C separation logic (`Lang`, `Heap`, `WP`, `Adequacy`, `Contract`, `Libc`, `Auto`) |
| [`lean/Musl/`](lean/Musl/) | 0 TCB | Compiled musl C (`Musl.All`, 236 TUs) and glibc ABI bridge (`Musl.Glibc`, 3 TUs) |
| [`lean/Tests/`](lean/Tests/), [`lean/Tool/`](lean/Tool/) | 0 TCB | Single-semantics executors (`Run`, `IoOracle`), litmus suite, `cproof` audit CLI |
| [`tools/`](tools/) | 0 TCB* | Pure-`std` Rust CLI (`diff`, `diff-curl`, `footprint`, `watchdog`; links `TCB/c2lean/`) |
| [`tests/`](tests/) | 0 TCB | Local C differential test suite (`99` `.c` programs verified vs Clang ASan/UBSan + `-O2`) |
| [`projects/`](projects/) | 0 TCB | Per-project build & translation configs (`curl`, `mbedtls`, `zlib`, `libpsl`, `musl`) |
| [`patches/`](patches/) | 0 TCB | Release-mode CLI-reproducible upstream memory-bug patches |

---

## Where to Read What

| If you want to know… | Read |
|---|---|
| every trusted component in the repository | [TCB/README.md](TCB/README.md) |
| the top-level theorem and contract proved for `curl` | [lean/Curl/Contract.lean](lean/Curl/Contract.lean) |
| target, current state, soundness ledger, and roadmap | [docs/PLAN.md](docs/PLAN.md) |
| semantics, single-IR `.olean` pipeline, and TCB architecture | [docs/SEMANTICS.md](docs/SEMANTICS.md) |
| normative rule-by-rule UB definitions | [docs/UB-STANDARD.md](docs/UB-STANDARD.md) |
| `curl` builds, pins, and differential test results | [projects/curl/README.md](projects/curl/README.md) |
| binding rules for contributors and coding agents | [AGENTS.md](AGENTS.md) |

---

## Prerequisites & Verification Gate

- Lean 4 via [elan](https://github.com/leanprover/elan) (toolchain pinned in [lean-toolchain](lean-toolchain))
- Rust (stable) with `cargo` (empty `[dependencies]` in [tools/Cargo.toml](tools/Cargo.toml))
- Clang, CMake, Perl (for differential C corpora and `curl` tests)
- Docker (only to build the static `curl` binary or export the reference bundle)

Lean packages: exactly three, pinned by commit in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) — `iris-lean` `0e7603a8`, `batteries` `b4b25a38`, and `Qq` `ff055a2f`. Only `lean/Logic/` may import them; `TCB/` never does (`cproof check-arch`).

Run **one** build at a time, always wrapped in the bundled memory watchdog:

```bash
# 1. Pure-std Rust CLI
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2

# 2. Full verification gate — every command must pass before pushing to main
W="./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 --"
$W env LEAN_NUM_THREADS=2 lake build CoreLoader
$W env LEAN_NUM_THREADS=2 lake build Curl
$W env LEAN_NUM_THREADS=2 lake test                        # Rust tests, check-arch, litmus, tests/*.c, TCB & axiom audit
$W env LEAN_NUM_THREADS=2 lake exe cproof status           # Contract, proof, TCB & axiom dashboard
$W env LEAN_NUM_THREADS=2 lake test -- diff --only corpus  # Cerberus + GCC C-Torture vs Clang
```

Without `build/cerberus`, the corpus step runs the 99 local programs in `tests/`.

---

## Running `curl`'s Test Suite on the Semantics

Export the full reference bundle (static binary, test servers, and Core-IR for curl-core, mbedTLS, zlib, and libpsl):

```bash
docker build --output build/curl-core-musl .
```

Generate and build the git-ignored differential-test modules, then run `curl`'s `runtests.pl` with `Semantics.step` + `Libc.call` standing in for the `curl` binary:

```bash
./tools/target/release/oss-proof diff --only projects --ir-root build/curl-core-musl/ir \
  --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
  --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg
# Build Musl, cproof, CurlAll, Mbedtls, Zlib, Libpsl one at a time under the watchdog, then:
./tools/target/release/oss-proof diff-curl --module Curl.Code.All \
  --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All \
  --curl-tests build/curl-core-musl/curl/tests --ref-curl build/curl-core-musl/bin/curl \
  --tests "1 to 19" --fuel 3000000000 --timeout 120 --verbose
```

See [projects/curl/README.md](projects/curl/README.md) for the full curl-core results (**893** passing tests, 16 known gaps) and the `curl-full` audit tier.

---

## Contributing

Read [AGENTS.md](AGENTS.md) first; it applies to people and coding agents alike. In short: keep `main` gate-green, never add a `sorry` or custom `axiom`, enforce the 1:1–1:2 proof-to-C LoC budget by upgrading `lean/Logic/` instead of writing proof boilerplate, add a regression test for every semantic/translator change, and update documents in the same commit.

# oss-proof (`c-proof`)

Formal memory-safety verification and executable differential testing of the **`curl` CLI** — written in **Lean 4** and **pure-`std` Rust** only (zero external Rust crates, zero Python/shell/Make glue).

**Goal.** A machine-checked theorem (`Curl.safety` in [proof/Curl/Contract.lean](proof/Curl/Contract.lean)) proving that the `curl` command-line tool never runs into undefined behaviour — for every input, environment, signal timing and thread schedule — over one fixed, executable C2y semantics; and, along the way, real memory-safety bugs reproducible through the `curl` CLI.

---

## Quick Start

### 1. Build & run the pinned static musl `curl` binary (`env/Dockerfile`, commit + patch)

```bash
docker build -f env/Dockerfile --target curl-bin -t oss-proof-curl .
docker run --rm oss-proof-curl -V
```

Every upstream source (`curl`, `mbedTLS`, `zlib`, `libpsl`, `musl` + [env/patches/musl-ub.patch](env/patches/musl-ub.patch)) is pinned by commit in [env/Dockerfile](env/Dockerfile) — HTTP/1 (`http`, `https`, `file`), threaded resolver, pure C (no assembly / no SIMD).

### 2. Inspect the contract, proofs, and TCB status

```bash
# 1. Build the pure-std Rust CLI (c2lean translator, diff runners, watchdog)
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2

# 2. Check the live verification dashboard (contract, TCB sizes, standard-axiom audit)
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake exe cproof status
```

### 3. Read the public entry contract ([proof/Curl/Contract.lean](proof/Curl/Contract.lean))

Only `src/tool_main.c:main` carries a public contract (defined in [proof/Curl/Code.lean](proof/Curl/Code.lean) using the zero-TCB `c_contract` notation in [tcb/Core/Notation.lean](tcb/Core/Notation.lean)):

```lean
c_contract "main" (argc : int, argv : char**) -> int
  requires argc >= 0 && posix_argv(argc, argv)
  ensures  no_ub
```

- **Front-door theorem:** [proof/Curl/Contract.lean](proof/Curl/Contract.lean) (`Curl.safety`, 66 LOC)
- **Non-vacuity witnesses:** [proof/Curl/NonVacuity.lean](proof/Curl/NonVacuity.lean) (`safety_nonvacuous`, `contract_pre_satisfiable`)
- **All trusted code in one folder:** [tcb/](tcb/README.md) — everything outside `tcb/` is **0 TCB** and kernel-checked by Lean 4.

---

## Status (2026-12-11)

| | |
|---|---|
| **Default branch** | `main` (CI runs on `main`) |
| **Semantics** | One total, executable `Semantics.step` + `Libc.call` ([tcb/Semantics/](tcb/Semantics/), [tcb/Libc/](tcb/Libc/)); asynchronous signals modelled; threads next |
| **Trusted base (`tcb/`)**, measured by `lake test` | Kernel (`Core` + `Semantics` + `Spec`) **2,072 / 5,000 LOC** · C-to-IR translator (`tcb/c2lean`) **9,532 LOC** · libc/syscall model (`tcb/Libc`) **2,503 LOC** |
| **Translated C codebase (0 TCB)** | All **605** `curl-core` translation units checked into `proof/`: `curl` (**236** in `proof/Curl/Code/All/`), `mbedTLS` (**116** in `proof/Mbedtls/All/`), `zlib` (**15** in `proof/Zlib/All/`), `libpsl` (**2** in `proof/Libpsl/All/`), `musl` (**236** in `proof/Musl/All/` + 3 glibc bridge units) |
| **Program logic & Proofs** | Iris separation logic (`proof/Logic/`, 17,125 LOC, **2,346 declarations**) + `Curl.safety` (`proof/Curl/IrisProof/`, 6,948 LOC, **2,496 declarations**): **22 TUs / 146 functions** proved (**18 `curl` TUs / 142 functions**: `tool_main`, `tool_stderr`, `timediff`, `strcopy`, all 12 non-variadic `dynbuf` functions, all 18 `warnless` functions, all 4 `strdup` functions, all 7 `bufref` functions, all 6 `strcase` functions, all 12 `llist` functions, `nonblock`, `wait`, all 5 `strequal` functions, all 5 `slist` functions, all 22 `strparse` functions, all 9 `timeval` functions, all 11 `splay` functions, and all 23 `hash` functions + **4 `musl` TUs / 4 functions**: `explicit_bzero`, `gettimeofday`, `__secs_to_tm`, `gmtime_r`), 4 unlinked `main` callees assumed; **0 `sorry`**, standard axioms only |
| **Tests** | **84/84** Rust unit tests · **80/80** semantic litmus tests · **99/99** local C tests (`tests/*.c`) and **1,348** external corpus programs (**1,447 / 1,617** total) agreeing with Clang, **0 mismatches**, **0 missed UB** · `curl` test suite on curl-core (**893** pass, 16 known gaps, 8 CI shards) and `curl-full` (16 CI shards) |
| **Next** | Continue the `multi` vertical slice (`lib/multi_ntfy.c`, `lib/multi_ev.c`, `lib/multi.c`) and connect `tool_msgs`/`tool_cfgable`/`tool_operate` to `main` (adding varargs & bit-fields to `proof/Logic/`) under the strict 1:1–1:2 proof-to-C LoC budget; add threads to `tcb/Semantics` (Phase 1); close the 16 curl-core test gaps and HTTPS ([docs/PLAN.md](docs/PLAN.md) §5) |

---

## Architecture & Repository Layout

```text
C source ──► tcb/c2lean  (trusted: pure-std Rust Clang-AST → Core-IR translator)
                │  one `core_tu` Lean module per C file under proof/Curl/Code/
                ▼
      Core.TranslationUnit constants in .olean  (checked by Lean 4 kernel)
                │
      ┌─────────┴────────────────────────────────┐
      ▼                                          ▼
 Execution (tests)                         Proofs (0 TCB)
 proof/Tests/{Run,IoOracle}                proof/Logic/          (Iris separation logic + Auto)
 iterate tcb/Semantics + tcb/Libc          proof/Curl/IrisProof/ (fnHolds specs & proofs)
 (trusted: tcb/Semantics, tcb/Libc)        tcb/Spec/ContractSafety (trusted statement)
```

| Path | Trust | Content |
|---|---|---|
| [`tcb/`](tcb/README.md) | **Trusted** | **All** trusted code in one directory: `Core/`, `CoreLoader/`, `Semantics/`, `Spec/`, `Libc/`, `c2lean/` |
| [`env/`](env/) | Ref only | Reproducible commit+patch build environment: [`Dockerfile`](env/Dockerfile) (`--target curl-bin` & `export`), `Dockerfile.dockerignore`, and [`patches/musl-ub.patch`](env/patches/musl-ub.patch) |
| [`proof/Curl/Contract.lean`](proof/Curl/Contract.lean) | 0 TCB | Front-door contract & top-level theorem `Curl.safety` |
| [`proof/Curl/Code.lean`](proof/Curl/Code.lean), [`Code/All/`](proof/Curl/Code/All/) | 0 TCB | Public `c_contract` entry & all **236** mechanically translated `curl-core` C translation units |
| [`proof/Mbedtls/`](proof/Mbedtls/), [`Zlib/`](proof/Zlib/), [`Libpsl/`](proof/Libpsl/) | 0 TCB | All mechanically translated static dependencies of `curl-core`: `mbedTLS` (**116** TUs), `zlib` (**15** TUs), `libpsl` (**2** TUs) |
| [`proof/Curl/IrisProof/`](proof/Curl/IrisProof/) | 0 TCB | Iris separation-logic function specifications (`fnHolds`) & proofs |
| [`proof/Curl/NonVacuity.lean`](proof/Curl/NonVacuity.lean) | 0 TCB | Unconditional non-vacuity & precondition satisfiability witnesses |
| [`proof/Curl/Math/`](proof/Curl/Math/) | 0 TCB | Pure mathematical models & invariants (0 imports from C/Semantics/Logic) |
| [`proof/Logic/`](proof/Logic/) | 0 TCB | Iris-based C separation logic (`Lang`, `Heap`, `WP`, `Adequacy`, `Contract`, `Libc`, `Auto`) |
| [`proof/Musl/`](proof/Musl/) | 0 TCB | Compiled musl C (`Musl.All`, 236 TUs) and glibc ABI bridge (`Musl.Glibc`, 3 TUs) |
| [`proof/Tests/`](proof/Tests/), [`proof/Tool/`](proof/Tool/) | 0 TCB | Single-semantics executors (`Run`, `IoOracle`), litmus suite, `cproof` audit CLI |
| [`tools/`](tools/) | 0 TCB* | Pure-`std` Rust CLI (`diff`, `diff-curl`, `footprint`, `watchdog`; links `tcb/c2lean/`) |
| [`tests/`](tests/) | 0 TCB | Local C differential test suite (`99` `.c` programs verified vs Clang ASan/UBSan + `-O2`) |
| [`projects/`](projects/) | 0 TCB | Per-project translation configs & musl shims (`curl`, `mbedtls`, `zlib`, `libpsl`, `musl`) |

---

## Where to Read What

| If you want to know… | Read |
|---|---|
| every trusted component in the repository | [tcb/README.md](tcb/README.md) |
| the top-level theorem and contract proved for `curl` | [proof/Curl/Contract.lean](proof/Curl/Contract.lean) |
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

Lean packages: exactly three, pinned by commit in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) — `iris-lean` `0e7603a8`, `batteries` `b4b25a38`, and `Qq` `ff055a2f`. Only `proof/Logic/` may import them; `tcb/` never does (`cproof check-arch`).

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
docker build -f env/Dockerfile --output build/curl-core-musl .
```

All **369** Lean modules for `curl-core`, `mbedTLS`, `zlib`, and `libpsl` (plus **236** `musl` modules) are checked into `proof/` and built directly with `lake build`. To run `curl`'s `runtests.pl` with `Semantics.step` + `Libc.call` standing in for the `curl` binary:

```bash
# Build Musl, cproof, CurlAll, Mbedtls, Zlib, Libpsl one at a time under the watchdog, then:
./tools/target/release/oss-proof diff-curl --module Curl.Code.All \
  --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All \
  --curl-tests build/curl-core-musl/curl/tests --ref-curl build/curl-core-musl/bin/curl \
  --tests "1 to 19" --fuel 3000000000 --timeout 120 --verbose
```

To regenerate the checked-in Lean modules after updating pins or `tcb/c2lean`:

```bash
./tools/target/release/oss-proof diff --only projects --ir-root build/curl-core-musl/ir \
  --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
  --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg
```

See [projects/curl/README.md](projects/curl/README.md) for the full curl-core results (**893** passing tests, 16 known gaps) and the `curl-full` audit tier.

---

## Contributing

Read [AGENTS.md](AGENTS.md) first; it applies to people and coding agents alike. In short: keep `main` gate-green, never add a `sorry` or custom `axiom`, enforce the 1:1–1:2 proof-to-C LoC budget by upgrading `proof/Logic/` instead of writing proof boilerplate, add a regression test for every semantic/translator change, and update documents in the same commit.

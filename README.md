# oss-proof (`c-proof`)

Formal memory-safety verification and executable differential testing of real, unmodified C programs, written in **Lean 4** and **pure-`std` Rust** only (no external Rust crates, no Python/shell/Make glue).

**Goal.** A machine-checked theorem that the `curl` command-line tool never runs into undefined behaviour — for every input, environment, signal timing and thread schedule — stated over one fixed, executable C2y semantics; and, along the way, real memory-safety bugs reproducible through the `curl` CLI.

**The program being proved ("curl-core").** A fully static `curl` linked against musl libc: HTTP/1 only (`http`, `https`, `file`), mbedTLS, zlib, libpsl, upstream's default threaded resolver, no assembly. Every source is pinned by commit in [projects/curl/Dockerfile](projects/curl/Dockerfile). See [projects/curl/README.md](projects/curl/README.md).

## Where to read what

| If you want to know… | Read |
|---|---|
| what we are aiming at, what is done, what is next, what is trusted | [docs/PLAN.md](docs/PLAN.md) |
| how the semantics, the IR pipeline and the trusted base are built | [docs/SEMANTICS.md](docs/SEMANTICS.md) |
| exactly which behaviours count as undefined | [docs/UB-STANDARD.md](docs/UB-STANDARD.md) |
| what the curl builds are and how to reproduce them | [projects/curl/README.md](projects/curl/README.md) |
| the rules for changing this repository (people and agents) | [AGENTS.md](AGENTS.md) |

The default branch is `develop`; CI runs on it. (A branch named `main` exists and holds an older, unrelated code base.)

## Status (2026-12-10)

| | |
|---|---|
| Semantics | one total, executable `Semantics.step` + `Libc.call`; asynchronous signals modelled; threads not yet |
| Trusted base, measured by `lake test` | kernel (`Core` + `Semantics` + `Spec`) **2,063 / 5,000 LOC** · C-to-IR translator **9,292 LOC** · libc/syscall model **2,500 LOC** |
| libc | 236 musl translation units run as ordinary compiled C on the semantics |
| Proofs | `DemoCli.Final.safety` (whole program); `Curl.Final.safety` for `main` with 18 curl functions proved and 4 callees still assumed; 0 `sorry`, standard axioms only |
| Tests | 80 Rust unit tests · 80 semantic litmus tests · 93 local C programs and 1,327 external ones agreeing with Clang, 0 mismatches · curl's own test suite on the proof object (893 tests pass, 16 known gaps, 8 CI shards) and on upstream head with every protocol (16 CI shards) |
| Next | program logic rebuilt on Iris; threads in the semantics; the 16 tests of curl's suite the model does not pass on curl-core, and HTTPS ([docs/PLAN.md](docs/PLAN.md) §5, Phase 4) |

## How it fits together

```text
C source ──► oss-proof c2lean                       (trusted: translator)
                │  one `core_tu` Lean module per C file, under lean/Projects/<P>/Code/
                ▼
      Core.TranslationUnit constants in .olean       (checked by the Lean kernel)
                │
      ┌─────────┴──────────────────────────┐
      ▼                                    ▼
 Execution (tests)                    Proofs
 Tests.Run / Tests.IoOracle           Logic/Interface  (program logic, not trusted)
 iterate Semantics.step + Libc.call   Logic/Soundness  (every rule proved against step)
 (trusted: semantics, libc model)     Spec.ContractSafety  (the theorem statement, trusted)
```

- **One IR.** The tests execute and the proofs reason about the same compiled `.olean` definitions.
- **One semantics.** No modes, no policy switches, no second interpreter.
- **Differential testing** compares the model with Clang builds (`-O0` ASan/UBSan and `-O2`) on C test corpora, and with the native `curl` binary on curl's own test suite.

## Prerequisites

- Lean 4 via [elan](https://github.com/leanprover/elan) (the toolchain in `lean-toolchain` is installed on first use)
- Rust (stable) with `cargo`
- Clang, CMake, Perl (for the C corpora and curl's test suite)
- Docker (only to rebuild the curl reference image)

Lean packages: exactly three, pinned by commit in `lake-manifest.json` and fetched by the first `lake build` — [`iris-lean`](https://github.com/leanprover-community/iris-lean) `0e7603a8` and the two it needs, `batteries` `b4b25a38` and `Qq` `ff055a2f`. Only the program logic imports them; the trusted layers do not (`lake test` checks this). Building Iris from source takes about 2 minutes once (measured 2026-12-10: 623 jobs, 115 s, peak 2.2 GB). `tools/Cargo.toml` has no crates.

## Build and check

Lean builds are memory-hungry. Run **one** build at a time and always through the bundled watchdog, which kills the whole process tree if it exceeds the memory limit or the host runs low.

```bash
# 1. The Rust CLI (translator, test drivers, watchdog)
RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2

# 2. The gate — every line must succeed before a change is pushed
W="./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 --"
$W env LEAN_NUM_THREADS=2 lake build CoreLoader
$W env LEAN_NUM_THREADS=2 lake build DemoCli
$W env LEAN_NUM_THREADS=2 lake build Curl
$W env LEAN_NUM_THREADS=2 lake test                        # unit tests, litmus, local C programs,
                                                           # layer and trusted-base audit, axiom check
$W env LEAN_NUM_THREADS=2 lake test -- diff --only corpus  # C corpora vs Clang
```

`lake test` prints the three trusted-base sizes and, for each final theorem, the axioms it depends on. The external corpora (Cerberus, GCC torture, …) are used when cloned to `build/cerberus`; without them the corpus step runs the 93 local programs only.

## The curl reference image

```bash
docker build -f projects/curl/Dockerfile --output build/curl-core-musl .
```

This builds the pinned static `curl` and curl's test servers, and translates the sources of curl, mbedTLS, zlib and libpsl with this repository's `c2lean`. Output: `bin/curl`, the linker map, the libraries, the Core-IR of every source file (`ir/<project>/`), curl's test tree (`curl/`), and `VERSIONS`. The image is the **differential-test reference only**; no proof build reads from it.

## Running curl's test suite on the model

The model stands in for the `curl` binary in curl's own `runtests.pl`. It executes the Core-IR the image exported — curl-core with mbedTLS, zlib and libpsl, linked with the compiled musl — and the native binary of the same image is the reference:

```bash
./tools/target/release/oss-proof diff --only projects --ir-root build/curl-core-musl/ir \
  --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
  --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg      # Lean modules from the IR
# lake build Musl, cproof, CurlAll, Mbedtls, Zlib, Libpsl — one at a time under the watchdog, then:
./tools/target/release/oss-proof diff-curl --module Curl.Code.All \
  --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All \
  --curl-tests build/curl-core-musl/curl/tests --ref-curl build/curl-core-musl/bin/curl \
  --tests "1 to 19" --fuel 3000000000 --timeout 120 --verbose
```

On 2026-12-10 the model passed 893 tests of curl's suite, locally and in CI, on a host without stunnel; 16 known gaps are left out of the run. They need a second thread (5), stop at undefined behaviour in libpsl (6) or at mbedTLS's pointer masking (2), are too slow (2), or fail on the reference too (1); HTTPS tests need stunnel and stop at the pointer masking as well. Details, and the older `curl-full` configuration that CI keeps running for the other protocols, are in [projects/curl/README.md](projects/curl/README.md).

## Repository layout

| Path | Content |
|---|---|
| `lean/Core`, `lean/Semantics`, `lean/Spec` | IR, operational semantics, theorem statement — **trusted** |
| `lean/Libc*.lean` | allocator, byte primitives, Linux syscalls — **trusted** |
| `lean/Musl/All`, `lean/Musl/Glibc` | compiled musl C, and the glibc ABI bridge linked in front of it for programs translated against glibc headers (generated) |
| `lean/Logic/Interface`, `lean/Logic/Soundness` | the first-order program logic and its soundness proof (in use; to be replaced) |
| `lean/Logic/{Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` | the program logic on Iris and its symbolic executor (being built, [docs/PLAN.md](docs/PLAN.md) §5 Phase 2; `DemoCli` is proved on it in `DemoCli/IrisProof.lean`, four `dynbuf` functions of curl in `Curl/IrisProof/`) |
| `lean/Projects/<P>` | generated code, specifications, proofs and final theorem of project `P` |
| `lean/Tests`, `lean/Tool` | executors, litmus tests, the `cproof` test driver |
| `tools/` | the `oss-proof` CLI: `c2lean`, `diff`, `diff-curl`, `footprint`, `watchdog` (`tools/src/c2lean` is **trusted**) |
| `projects/` | per-project build and translation configuration, reference Dockerfile |
| `tests/sem-diff` | C programs for the differential test |
| `patches/` | fixes for bugs found in upstream projects |

## Contributing

Read [AGENTS.md](AGENTS.md) first; it applies to people and to coding agents alike. In short: keep the gate green, never add a `sorry` or an axiom, give every semantic or translator change a regression test, and update the documents in the same change that makes them stale.

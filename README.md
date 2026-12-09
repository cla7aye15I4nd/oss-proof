# oss-proof (`c-proof`)

A **Lake-centric** Lean 4 formal memory-safety verification framework for real unmodified C programs, built strictly in **Lean 4 + pure-`std` Rust** (zero external Rust crates, zero Python/shell/Make glue).

## Architecture

- **`lean/Core/`**: LP64 types (`Types`), explicit side-effect-free `Core.IR` (`IR`), unified `requires`/`ensures` public contract AST (`Contract`), and mechanical translation-unit linking (`Unit`).
- **`lean/Semantics/`**: Pure C11 TCB operational semantics (`Value`, `Mem`, `Ext` with `ExtFn`/`Oracle`/`OSState`, `Eval` pure arithmetic/pointer evaluators, and `Step`: the executable, total small-step function `Semantics.step`). Safety theorems are stated about this function and tests run it. Contains zero libc definitions.
- **`lean/Libc/`**: Executable C11/POSIX/glibc external-function model (416 symbols across `Common`, `Alloc`, `AllocExt`, `MemStr`, `StringExt`, `Format`, `Stdio`, `PosixFd`, `PosixFs`, `PosixNet`, `PosixSys`, `Builtins`, composed into `Libc.call`), decoupled from the pure C11 kernel and trusted by every theorem that instantiates it.
- **`lean/Tests/`**: `Tests.Run` and `Tests.IoOracle`, test drivers that iterate `Semantics.step` with `Libc.call` under an `Oracle` (fixed `refOracle` for corpus tests; real Linux syscall `Oracle` bridge for `curl` CLI tests; zero semantic rules of their own; see [docs/SEMANTICS.md](docs/SEMANTICS.md)), the semantic Litmus suite (`Tests.SemanticsLitmus`), and lossless JSON-vs-Lean roundtrip fixtures (`Tests.SemDiff`).
- **`lean/Logic/Interface/`**: Opaque program-logic barrier — separation-algebra axioms (`SepAlg`), structured `WP` rules (`WPRules`), libc/POSIX summaries (`LibcAxioms`), two-stage refinement (`Refine`), and pure-math proof-producing `VCGen`. Never imports `Semantics/`, `Logic/Soundness/`, or `Spec/`.
- **`lean/Logic/Soundness/`**: Soundness proofs bridging `Semantics/` to `Logic/Interface/` (`HeapPCM`, `ExprSound`, `MemSound`, `LibcSound`) and `Adequacy` into `Spec.ContractSafety`. `StepRel` and `LibcRel` are relational views of `Semantics.step` and `Libc.call`, proved to contain every transition of the functions.
- **`lean/Spec/`**: Minimal unified `ContractSafety` statement for external public contracts (whole-program `main(argc, argv)` or library APIs).
- **`lean/Projects/`**:
  - `DemoCli/`: end-to-end reference project verifying real `projects/demo_cli/src/demo_main.c` via `c2lean --core`, external contracts, pure-math refinement, and barrier checks.
  - `Curl/`: `curl` CLI `main(argc, argv)` memory-safety verification starting with Profile 0 (`http1-static-cli`; see [projects/curl/PROFILE0.md](projects/curl/PROFILE0.md)).
- **`tools/`**: Pure-`std` Rust CLI (`oss-proof`, zero external crates):
  - `oss-proof c2lean`: Clang JSON AST + target record layouts → Lean `Core.TranslationUnit` (`--core`) or compact JSON (`--core-json`).
  - `oss-proof diff`: Lean-vs-Clang differential runner on `Semantics.step` (local `tests/sem-diff/` + Cerberus/GCC-torture corpus with exit status, `stdout`, and UB comparison), plus translation of the multi-TU projects configured in `projects/*/project.cfg`.
  - `oss-proof diff-curl` & `oss-proof run-curl`: Native upstream `curl/tests/runtests.pl` differential runner & Linux syscall `Oracle` proxy driving `Semantics.step` + `Libc.call` directly.
  - `oss-proof watchdog`: Process-tree memory (`VmRSS + VmSwap` + host `MemAvailable` floor) and timeout guard with full process-group `SIGKILL`, replacing `systemd-run --user --scope` on Linux.

## Commands

[lakefile.toml](lakefile.toml) configures Lean's native per-process memory cap (`-M 3072 -j 2`), warnings-as-errors (`warningAsError = true`), and `testDriver = "cproof"`:

```bash
LEAN_NUM_THREADS=2 lake build DemoCli   # Build framework + DemoCli
LEAN_NUM_THREADS=2 lake build Curl      # Build framework + Curl
lake test                               # Full gate: Rust unit tests (-D warnings) + opaque barrier +
                                        # sem Litmus + forward diff-test + local corpus + TCB/axiom audit
lake test -- DemoCli                    # Run full gate on a single project
lake test -- diff                       # Extended diff suite (local + Cerberus/GCC-torture) + project translation
lake clean                              # Clean Lean build artifacts
```

On Linux, build `oss-proof` once (`cargo build --release --manifest-path tools/Cargo.toml -j 2`) and wrap heavy `lake build`/`lake test` commands with `./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- env LEAN_NUM_THREADS=2 <cmd>` (build one target at a time, and use `LEAN_NUM_THREADS=1` after editing core files) so any memory spike is killed immediately before starving the host — without `systemd-run`, Docker, or wrapper scripts.

### Enabling External Differential Suites (`lake test -- diff`)

`lake test -- diff` always verifies `tests/sem-diff/*.c` + JSON roundtrips out of the box, and automatically includes:
- **Cerberus + GCC C-Torture (1,500+ C tests)** when cloned into `build/cerberus`:
  ```bash
  git clone --depth 1 https://github.com/rems-project/cerberus.git build/cerberus
  ```
- **Translation of multi-TU projects (`projects/*/project.cfg`)**, e.g. all 235 translation units of `curl` Profile 0 when `build/curl-profile0` is built per [projects/curl/PROFILE0.md](projects/curl/PROFILE0.md). Projects are translated, not run.

Pass extra options directly, e.g. `lake test -- diff --only corpus` or `lake test -- diff --only projects` (or `--project projects/curl/project.cfg`).

## Contributing & Agent Workflow

See [docs/PLAN.md](docs/PLAN.md) for the targets and the plan, and [AGENTS.md](AGENTS.md) for the complete two-language standard, Lean 4 / `curl` coding conventions, architectural barrier rules, phased verification roadmap, and strict upstream memory-bug policy (Release-mode ASan/UBSan/LSan reproducible directly via `curl` CLI; original patch format with reproduce command and sanitizer trace in the commit message; no new markdown advisories).

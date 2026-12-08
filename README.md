# oss-proof (`c-proof`)

A **Lake-centric** Lean 4 formal memory-safety verification framework for real unmodified C programs, built strictly in **Lean 4 + pure-`std` Rust** (zero external Rust crates, zero Python/shell/Make glue).

## Architecture

- **`lean/Core/`**: LP64 types (`Types`), explicit side-effect-free `Core.IR` (`IR`), unified `requires`/`modifies`/`ensures` contract AST (`Contract`), C DSL syntax (`Syntax`, `DSL`), and C emitter (`Core.EmitC`).
- **`lean/Semantics/`**:
  - TCB operational semantics: `Value` (exact bit-vectors & IEEE-754 float bounds), `Mem` (byte-granular blocks with subobject bounds, allocator domains & stack depth), `OS` (adversarial POSIX/libc transition relation), and `Step` (TU-scoped linkage & strict function-pointer signature checks).
  - Non-TCB executable engines (0 TCB): `Exec` (reference interpreter + 80-case UB Litmus suite) and `CliExec` (hash-indexed executor for linked multi-TU C binaries and large semantic test corpora).
- **`lean/Logic/Interface/`**: Opaque program-logic barrier — separation-algebra axioms (`SepAlg`), structured `WP` rules (`WPRules`), libc/POSIX summaries (`LibcAxioms`), two-stage refinement (`Refine`), and pure-math proof-producing `VCGen`. Never imports `Semantics/`, `Logic/Soundness/`, or `Spec/`.
- **`lean/Logic/Soundness/`**: Soundness proofs bridging `Semantics/` to `Logic/Interface/` (`HeapPCM`, `ExprSound`, `MemSound`, `LibcSound`) and `Adequacy` into `Spec.ContractSafety`.
- **`lean/Spec/`**: Minimal unified `ContractSafety` statement for DSL-annotated C functions (whole-program `main(argc, argv)` or library APIs).
- **`lean/Projects/`**:
  - `DemoCli/`: end-to-end reference project verifying `main(argc, argv)` via DSL contracts, pure-math refinement, and barrier checks.
  - `Curl/`: `curl` CLI `main(argc, argv)` memory-safety verification starting with Profile 0 (`http1-static-cli`; see [docs/CURL_PROFILE0.md](docs/CURL_PROFILE0.md)).
- **`tools/`**: Pure-`std` Rust CLI (`oss-proof`, zero external crates):
  - `oss-proof c2lean`: Clang JSON AST + target record layouts → Lean `Core.TranslationUnit` (`--core`) or compact JSON (`--core-json`).
  - `oss-proof diff`: unified Lean-vs-Clang differential runner (local `tests/sem-diff/` + Cerberus/GCC-torture corpus + 235-TU `curl` Profile-0 CLI).

## Commands

[lakefile.toml](lakefile.toml) configures Lean's native per-process memory cap (`-M 3072 -j 2`), warnings-as-errors (`warningAsError = true`), and `testDriver = "cproof"`:

```bash
LEAN_NUM_THREADS=2 lake build DemoCli   # Build framework + DemoCli
LEAN_NUM_THREADS=2 lake build Curl      # Build framework + Curl
lake test                               # Full gate: Rust unit tests (-D warnings) + opaque barrier +
                                        # 80 sem Litmus + 79 diff-test + 47 parity + TCB/axiom audit
lake test -- DemoCli                    # Run full gate on a single project
lake test -- diff                       # Unified external diff suite (local + Cerberus/GCC-torture + curl CLI)
lake clean                              # Clean Lean build artifacts
```

On Linux, wrap builds in the built-in kernel cgroup v2 scope (`systemd-run --user --scope -p MemoryMax=6G -p MemoryHigh=5G -p MemorySwapMax=0 -- <cmd>`) for hard OS-level OOM isolation without Docker or wrapper scripts.

### Enabling External Differential Suites (`lake test -- diff`)

`lake test -- diff` always verifies `tests/sem-diff/*.c` (47 tests) + JSON roundtrips out of the box, and automatically includes:
- **Cerberus + GCC C-Torture (1,300+ C11 tests)** when cloned into `build/cerberus`:
  ```bash
  git clone --depth 1 https://github.com/rems-project/cerberus.git build/cerberus
  ```
- **Real Upstream `curl` Profile-0 CLI (235 TUs + 83 CLI tests)** when `build/curl-profile0` is built per [docs/CURL_PROFILE0.md](docs/CURL_PROFILE0.md).

Pass extra options directly, e.g. `lake test -- diff --only corpus` or `lake test -- diff --only curl`.

## Contributing & Agent Workflow

See [AGENTS.md](AGENTS.md) for the complete two-language standard, Lean 4 / `curl` coding conventions, architectural barrier rules, phased verification roadmap, and strict upstream memory-bug policy (Release-mode ASan/UBSan/LSan reproducible directly via `curl` CLI; original patch format with reproduce command and sanitizer trace in the commit message; no new markdown advisories).

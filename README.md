# oss-proof (`c-proof`)

A Lean 4 formal memory-safety verification framework for real unmodified C programs, combining mechanical Clang-to-`Core.IR` translation (`oss-proof c2lean`), a mechanically enforced opaque separation-logic barrier, and large-scale Lean-vs-Clang differential testing.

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
- **`tools/`**: Pure-`std` Rust CLI (`oss-proof c2lean`, zero external crates) lowering Clang JSON ASTs and target record layouts into Lean `Core.TranslationUnit` (`--core`) or compact JSON (`--core-json`).

## Commands

```bash
make tools                # Build pure-std Rust CLI (oss-proof c2lean)
make test-tools           # Run Rust c2lean unit tests (RUSTFLAGS="-D warnings")
make framework            # Build Core, Semantics, Spec, Logic, Tests, Tool, cproof (--wfail)
make check-arch           # Enforce opaque barrier import DAG on compiled .olean graphs
make test-sem             # Run operational semantics & 80-case UB Litmus suite
make diff-test            # Run 79-case Lean-vs-Clang (-O0 ASan/UBSan & -O2) differential suite
make check-cli-parity     # Cross-check Semantics.CliExec vs TCB Semantics.Exec (47/47)
make test-sem-corpus      # Run Core-JSON differential corpus (local + 1,300+ Cerberus/GCC-torture when cloned)
make test-curl-cli        # Translate all 235 Profile-0 curl C files & diff-test 83 upstream CLI tests
make build P=DemoCli      # Build a single project (DemoCli or Curl)
make check P=DemoCli      # Full gate: build + check-arch + test-sem + diff-test + check-cli-parity + check-tcb
make check P=Curl         # Full verification gate for Curl
```

### Reproducible Docker Build (Resource-Bounded)

Use the included [Dockerfile](Dockerfile) to build and verify inside a clean container with explicit memory and CPU caps via a volume mount:

```bash
make docker-image
make docker-check P=DemoCli
# Or directly:
docker run --rm --memory=12g --cpus=4 -v "$PWD":/work -w /work oss-proof make check P=Curl
```

### Large External C11 Semantic Corpus

`make test-sem-corpus` automatically runs `tests/sem-diff/*.c` (47 tests) out of the box, and scales to **1,300+ real C11 tests** (Cerberus `ci/`, `pnvi_testsuite/`, `suite/`, `bytes/`, `tcc/`, and GCC C-Torture `execute/`) when [Cerberus](https://github.com/rems-project/cerberus) is cloned locally:

```bash
git clone --depth 1 https://github.com/rems-project/cerberus.git build/cerberus
make test-sem-corpus
```

## Contributing & Agent Workflow

See [AGENTS.md](AGENTS.md) for the complete architectural barrier rules, phased verification roadmap, mandatory pre-commit verification gate, and strict upstream memory-bug policy (Release-mode ASan/UBSan/LSan reproducible directly via `curl` CLI; original patch format with reproduce command and sanitizer trace in the commit message; no new markdown advisories).

# Working in `oss-proof` (`c-proof`)

`oss-proof` (`c-proof`) is a Lean 4 formal memory-safety verification framework for real unmodified C programs mechanically translated into `Core.IR` via `oss-proof c2lean`. It uses a single unified C-DSL contract mechanism (`requires` / `modifies` / `ensures`) applicable both to whole-program `main(argc, argv)` safety (starting with the `curl` CLI) and to standalone library APIs.

---

## 1. Project Direction & Phased Roadmap

1. **Stage 0 — Semantics & Translator Grounding (Always Green)**:
   - Maintain mechanical Clang-to-`Core.IR` lowering in `tools/` (`oss-proof c2lean --core` / `--core-json`) and minimal TCB operational C11/POSIX semantics in `lean/Semantics/{Value,Mem,OS,Step}.lean`.
   - Validate every semantic rule and translator fix differentially against Clang (`-O0` ASan/UBSan + `-O2`) via `make test-tools`, `make test-sem`, `make diff-test`, `make check-cli-parity`, `make test-sem-corpus` (local + Cerberus/PNVI/TCC/GCC C-Torture corpus), and `make test-curl-cli` (all 235 Profile-0 `curl` C files + 83 upstream `curl` CLI tests).
2. **Stage 1 — Proof Infrastructure & Libc Axioms**:
   - Grow the pure-math proof engine in `lean/Logic/Interface/` (reflective AC frame cancellation, proof-producing `VCGen`, loop/call/struct rules) and sound libc/POSIX summaries in `lean/Logic/Soundness/LibcSound.lean` covering the 98 external symbols used by `curl` Profile 0 (see [docs/CURL_PROFILE0.md](docs/CURL_PROFILE0.md)).
   - Keep `Logic/Interface/` completely decoupled from operational semantics and keep TCB ≤ 2,000 LOC.
3. **Stage 2 — Bottom-Up Modular Proof of `curl` Profile 0 (`lean/Projects/Curl/`)**:
   - Mechanically translate target C files (`oss-proof c2lean --core`) into `Projects/Curl/Code/`. Only `src/tool_main.c:main(argc, argv)` carries a public DSL contract (0 TCB internal specs).
   - Build pure mathematical models & data-structure invariants in `Projects/Curl/Math/`.
   - Prove internal `FnValid` summaries bottom-up in `Projects/Curl/Proof/` (`curlx/*` and containers `llist`/`dynbuf`/`hash`/`slist` → `libcurl` URL/HTTP/1.1/transfer core → `src/tool_*` CLI frontend → `src/tool_main.c:main`), retiring each assumption in `ToolMainInternalDeps` until `extraTUs = []`.
   - Keep `Projects/Curl/FinalTheorem.lean` assembling `Spec.ContractSafety` plus non-vacuity witnesses (`contract_pre_satisfiable`).
4. **Stage 3 — Profile & Project Expansion**:
   - Incrementally verify additional `curl` build profiles (TLS, compression, extra protocols) or onboard new `Projects/<Name>/` targets using the same opaque barrier.

---

## 2. Repository Map & Opaque Barrier (Enforced by `make check-arch`)

`cproof check-arch` mechanically audits the compiled `.olean` import DAG:

| Layer / Path | Responsibility | Forbidden Transitive Imports |
|---|---|---|
| `lean/Core/` | LP64 types (`Types`), side-effect-free `Core.IR` (`IR`), contracts (`Contract`), C DSL (`Syntax`, `DSL`), C emitter (`Core.EmitC`) | `Semantics`, `Logic`, `Spec` |
| `lean/Semantics/` | TCB semantics (`Value`, `Mem`, `OS`, `Step`) + non-TCB executors (`Exec`, `CliExec`) | `Logic`, `Spec` |
| `lean/Spec/` | Minimal TCB `ContractSafety` definition over `Core` and `Semantics` | *(TCB leaf)* |
| `lean/Logic/Interface/` | Opaque program logic (`SepAlg`, `WPRules`, `LibcAxioms`, `Refine`, pure-math `VCGen`, `SimpSets`) | `Semantics`, `Logic.Soundness`, `Spec` |
| `lean/Logic/Soundness/` | Only bridge importing both `Semantics/` and `Logic/Interface/` + `Spec/` (`HeapPCM`, `ExprSound`, `MemSound`, `LibcSound`, `Adequacy`) | *(Bridge layer)* |
| `lean/Projects/<P>/Code/` | Mechanically translated `Core.IR` units + public DSL contract(s) | `Semantics`, `Logic`, `Spec` |
| `lean/Projects/<P>/Math/` | Pure mathematical models & invariants (Stage 2 refinement) | `Core`, `Semantics`, `Logic`, `Spec` |
| `lean/Projects/<P>/Proof/` | Parameterized `Logic.Interface` proofs & internal summaries (0 TCB) | `Semantics`, `Logic.Soundness`, `Spec` |
| `lean/Projects/<P>/FinalTheorem.lean` | Instantiates `Logic.Soundness` + `Adequacy` → `Spec.ContractSafety` & non-vacuity | *(Assembly leaf)* |
| `lean/Tool/` & `lean/Tests/` | `cproof` CLI (`check-arch`, `check-tcb`, `test-sem`, `diff-test`, `run-cli`, `check-json-eq`, `check-cli-parity`, `eval-json-batch`) & forward `SemDiff` tests | *(Non-TCB)* |
| `tools/` | Pure-`std` Rust `oss-proof c2lean` translator (`--core` / `--core-json`, zero external crates) | *(Standalone CLI)* |
| `scripts/` | Differential test runners (`test_sem_corpus.py`, `test_curl_cli.py`) | *(Standalone)* |

---

## 3. Agent Workflow

Follow this sequence for every change:

1. **Respect the Abstraction Barrier**:
   - Never import `Semantics/` or `Logic/Soundness/` into `Logic/Interface/` or `Projects/<P>/Proof/`.
   - Never write MetaM symbolic execution over operational small-step continuations. Proof automation lives in `Logic/Interface/` as pure mathematical functions backed by pure soundness theorems; upper proofs discharge pure goals (`Int`, `Nat`, `BitVec`, `List UInt8`, predicates).
2. **Validate Semantics & Translation Before Scaling Proofs**:
   - When adding or fixing a C construct, `c2lean` lowering rule, or libc behavior, first add a regression test (in `tools/src/c2lean/tests.rs` and/or `tests/sem-diff/`) and verify Lean-vs-Clang agreement (`make test-tools`, `make test-sem`, `make diff-test`, `make check-cli-parity`, `make test-sem-corpus`).
   - Keep `Semantics.CliExec` in parity with TCB `Semantics.Exec`.
3. **Keep Generated Code Mechanical & Proofs Modular**:
   - Generate `Projects/<P>/Code/*.lean` with `oss-proof c2lean --core`. Do not hand-edit translated C bodies to work around proof difficulties.
   - Keep all internal function summaries inside `Projects/<P>/Proof/` (0 TCB). Only public API entry points (for CLI verification, `main`) carry DSL contracts.
4. **Run the Full Verification Gate Before Every Commit**:
   ```bash
   make test-tools          # Rust c2lean unit tests (RUSTFLAGS="-D warnings")
   make check P=DemoCli     # Build (--wfail) + check-arch + test-sem + diff-test + check-cli-parity + check-tcb
   make check P=Curl        # Same full gate for Curl
   make test-sem-corpus     # Forward JSON differential corpus (local + Cerberus/GCC-torture when cloned)
   make test-curl-cli       # End-to-end 235-TU curl CLI differential suite (when build/curl-profile0 exists)
   ```
5. **Maintainability & Code Hygiene**:
   - Build and check **one project at a time** (`P=DemoCli`, then `P=Curl`), either via `Makefile` or inside a resource-bounded Docker container with a volume mount:
     ```bash
     docker build -t oss-proof .
     docker run --rm --memory=12g --cpus=4 -v "$PWD":/work -w /work oss-proof make check P=DemoCli
     ```
   - Mandatory invariants: **0 `sorry`**, **0 custom `axiom`**, **0 warnings** (`--wfail` in Lean, `-D warnings` in Rust), **TCB ≤ 2,000 LOC**, **0 dead code**, accurate documentation, never touch untracked user files, and never rewrite pushed git history.

---

## 4. Strict Upstream Memory-Bug & Patch Policy

When verification or testing uncovers a candidate bug in upstream `curl` (or another verified C codebase):

1. **Memory issues only, directly reproducible via `curl` in Release mode**:
   - Pursue **genuine memory-safety issues only** (OOB read/write, UAF, double/invalid free, stack overflow, uninitialized memory read, memory leak, or sanitizer-caught C UB).
   - Every upstream issue MUST be **directly reproducible through the `curl` CLI binary** (no synthetic internal-API harnesses) and MUST trigger **ASan / UBSan / LSan in Release mode** (e.g., `-O2 -DNDEBUG -fsanitize=address,undefined` without `DEBUGBUILD` or `DEBUGASSERT`).
   - If a finding does not trigger ASan/UBSan/LSan in Release mode through `curl` directly, do **not** reproduce, report, or patch it.
2. **Original patch format & commit message only (no new markdown)**:
   - Follow the upstream project's original coding style and patch format (`git format-patch` / upstream conventions).
   - Place the exact reproduce command (`curl ...`) and Release-mode sanitizer output directly in the commit message.
   - Do **not** create new markdown files for bug reports, advisories, or patches.

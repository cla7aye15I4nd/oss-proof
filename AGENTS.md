# Working in `oss-proof` (`c-proof`)

`oss-proof` (`c-proof`) is a **Lake-centric** Lean 4 formal memory-safety verification framework for real unmodified C programs mechanically translated into `Core.IR` via the pure-`std` Rust CLI `oss-proof`. It uses a single unified external contract mechanism (`requires` / `ensures`) applicable both to whole-program `main(argc, argv)` safety and to standalone library APIs.

---

## 1. Project Direction & Phased Roadmap

[docs/PLAN.md](docs/PLAN.md) states the targets, the current state and the order of work; the stages below are its summary.

1. **Stage 0 — Semantics & Translator Grounding (Always Green)**:
   - Maintain mechanical Clang-to-`Core.IR` lowering (`oss-proof c2lean`) and minimal pure-C11 TCB operational semantics in `lean/Semantics/{Value,Mem,Ext,Eval,Step}.lean` (with modular libc/POSIX specs in `lean/Libc/` and the non-TCB test driver `lean/Tests/Run.lean`).
   - Validate every semantic rule and translator fix differentially against Clang (`-O0` ASan/UBSan + `-O2`) via `lake test` and `lake test -- diff` (local + Cerberus/PNVI/TCC/GCC C-Torture corpus, all run on `Semantics.step`; see [docs/SEMANTICS.md](docs/SEMANTICS.md)).
2. **Stage 1 — Proof Infrastructure & Libc Axioms**:
   - Grow the pure-math proof engine in `lean/Logic/Interface/` (reflective AC frame cancellation, proof-producing `VCGen`, loop/call/struct rules) and sound libc/POSIX summaries in `lean/Logic/Soundness/LibcSound.lean` covering standard C11/POSIX external symbols (see [projects/curl/PROFILE0.md](projects/curl/PROFILE0.md) for the `curl` Profile 0 inventory).
   - Keep `Logic/Interface/` completely decoupled from operational semantics and keep pure C11 kernel TCB ≤ 2,000 LOC.
3. **Stage 2 — Bottom-Up Modular Proof of `curl` Profile 0 (`lean/Projects/Curl/`)**:
   - Mechanically translate target C files (`oss-proof c2lean`) into `Projects/Curl/Code/`. Only `src/tool_main.c:main(argc, argv)` carries a public DSL contract (0 TCB internal specs).
   - Build pure mathematical models & data-structure invariants in `Projects/Curl/Math/`.
   - Prove internal `FnValid` summaries bottom-up in `Projects/Curl/Proof/` (`curlx/*` and containers `llist`/`dynbuf`/`hash`/`slist` → `libcurl` URL/HTTP/1.1/transfer core → `src/tool_*` CLI frontend → `src/tool_main.c:main`), retiring each assumption in `ToolMainInternalDeps` until `extraTUs = []`.
   - Keep `Projects/Curl/FinalTheorem.lean` assembling `Spec.ContractSafety` plus non-vacuity witnesses (`contract_pre_satisfiable`).
4. **Stage 3 — Profile & Project Expansion**:
   - Incrementally verify additional `curl` build profiles (TLS, compression, extra protocols) or onboard new `Projects/<Name>/` targets using the same opaque barrier.

---

## 2. Engineering & Coding Standards

### Strict Two-Language Standard (Zero Glue Languages)
- **Lean 4** (`lean/` + `lakefile.toml`): Core IR, operational semantics, opaque program logic, soundness proofs, project proofs, and the `lake test` driver (`cproof`).
- **Pure-`std` Rust** (`tools/` + `tools/Cargo.toml`): Native CLI (`oss-proof c2lean` and `oss-proof diff`), zero external crates (`[dependencies]` empty).
- **C** (`tests/sem-diff/`): Strictly for target-language verification test inputs.
- **Do NOT add Python scripts, shell wrapper scripts, `Makefile`s, or additional runtimes.** All orchestration lives natively in `lake` (`lakefile.toml` + `Tool/Main.lean`) and `oss-proof` (`tools/src/`).

### Coding Conventions (Borrowed from Lean 4 / Mathlib & Upstream `curl`)
- **Lean 4 (`lean/`)**:
  - `lakefile.toml` is the single source of truth for compiler flags (`moreLeanArgs = ["-M", "3072", "-j", "2"]`, `[leanOptions] warningAsError = true`, `testDriver = "cproof"`).
  - 2-space indentation; `/-! ... -/` module headers and `/-- ... -/` docstrings on public declarations; mark internal lemmas/helpers `private`; explicit `namespace ... end`; **0 `sorry`**, **0 custom `axiom`**, **0 warnings**.
- **Rust (`tools/`)**:
  - Pure `std` only; zero warnings under `RUSTFLAGS="-D warnings"` (checked automatically by `lake test`); zero `#[allow(dead_code)]`; unit tests colocated in modules (`#[cfg(test)]`).
- **Upstream `curl` C Style & Patch Conventions**:
  - Follow `curl`'s `CODE_STYLE.md` and `CONTRIBUTE.md` for any upstream patch: 2-space indentation, ≤ 79-column lines, `/* ... */` comments (no `//`), `area: short summary` commit subject, `git format-patch` format.

---

## 3. Repository Map & Opaque Barrier (Enforced by `lake test`)

`lake test` (`lake exe cproof check`) mechanically audits the compiled `.olean` import DAG:

| Layer / Path | Responsibility | Forbidden Transitive Imports |
|---|---|---|
| `lean/Core/` | LP64 types (`Types`), side-effect-free `Core.IR` (`IR`), external contracts (`Contract`), translation-unit linking (`Unit`) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/CoreLoader/` | Single-source-of-truth `.olean` loader (`core_tu` kernel-checked constant builder + `exprToTU` `.olean` extractor shared by proofs and `diff-curl`) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Semantics/` | Pure C11 TCB semantics (`Value`, `Mem`, `Ext`, `Eval`, `Step`): one executable total function `Semantics.step`, with an `Oracle` resolving nondeterminism | `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Libc/` | Executable C11/POSIX external-function model (`Common`, `Alloc`, `MemStr`, `PosixFd`, `Builtins` → `Libc.call`), trusted by every theorem that instantiates it | `Tests`, `Logic`, `Spec` |
| `lean/Spec/` | Minimal TCB `ContractSafety` definition over `Core` and `Semantics` | *(TCB leaf)* |
| `lean/Logic/Interface/` | Opaque program logic (`SepAlg`, `WPRules`, `LibcAxioms`, `Refine`, pure-math `VCGen`, `SimpSets`) | `Semantics`, `Libc`, `Tests`, `Logic.Soundness`, `Spec` |
| `lean/Logic/Soundness/` | Only bridge importing `Semantics/` (+ `Libc`) and `Logic/Interface/` + `Spec/`. `StepRel`/`LibcRel` are relational views of `step`/`Libc.call`, each proved to contain every transition of the function | *(Bridge layer)* |
| `lean/Projects/<P>/Code/` | Mechanically translated `Core.IR` units + public DSL contract(s) | `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Projects/<P>/Math/` | Pure mathematical models & invariants (Stage 2 refinement) | `Core`, `Semantics`, `Libc`, `Tests`, `Logic`, `Spec` |
| `lean/Projects/<P>/Proof/` | Parameterized `Logic.Interface` proofs & internal summaries (0 TCB) | `Semantics`, `Libc`, `Tests`, `Logic.Soundness`, `Spec` |
| `lean/Projects/<P>/FinalTheorem.lean` | Instantiates `Logic.Soundness` + `Adequacy` → `Spec.ContractSafety` & non-vacuity | *(Assembly leaf)* |
| `lean/Tool/` & `lean/Tests/` | `cproof` Lean test driver (`lake test`), `Tests.Run` (the only way a program is run: a loop over `Semantics.step` + `Libc.call`, no semantic rules of its own), `Tests.SemanticsLitmus`, & `Tests.SemDiff` | *(Non-TCB)* |
| `tools/` | Pure-`std` Rust CLI (`oss-proof c2lean`, `oss-proof diff`, `oss-proof diff-curl`, `oss-proof watchdog`, zero external crates; `tools/src/c2lean/` is explicitly audited in `[check-tcb]` as Compiler TCB) | *(Standalone CLI)* |

---

## 4. Agent Workflow

Follow this sequence for every change:

1. **Respect the Abstraction Barrier**:
   - Never import `Semantics/` or `Logic/Soundness/` into `Logic/Interface/` or `Projects/<P>/Proof/`.
   - Never write MetaM symbolic execution over operational small-step continuations. Proof automation lives in `Logic/Interface/` as pure mathematical functions backed by pure soundness theorems; upper proofs discharge pure goals (`Int`, `Nat`, `BitVec`, `List UInt8`, predicates).
2. **Validate Semantics & Translation Before Scaling Proofs**:
   - [docs/UB-STANDARD.md](docs/UB-STANDARD.md) is the normative list of what counts as undefined behaviour (C2y working draft + target choices). A change to a rule in `Semantics/` or `Libc/` updates the matching row there in the same commit.
   - When adding or fixing a C construct, `c2lean` lowering rule, or libc behavior, first add a regression test (in `tools/src/c2lean/tests.rs` and/or `tests/sem-diff/`) and verify Lean-vs-Clang agreement via `lake test` and `lake test -- diff`.
   - There is ONE semantics: the executable `Semantics.step` with `Libc.call`. Theorems are stated about it and the test driver `Tests.Run` runs it. Never add a semantic rule anywhere else: a new statement rule goes into `stepStmt`, a new external into `Libc/`, and the relational views in `Logic/Soundness/{StepRel,LibcRel}.lean` follow with their refinement proofs.
   - The semantics has no switches, modes or profiles: `Semantics.step` and `Libc.call` take no policy argument. When C leaves a choice, pick one behaviour, record it in `docs/UB-STANDARD.md`, and implement only that.
   - Programs are run only by `Tests.Run`, a loop over `Semantics.step`. Never add an interpreter, a fast path with its own rules, or an external modelled outside `Libc/`. A program the trusted semantics cannot run is a gap to record in `docs/UB-STANDARD.md`, not a reason for another executor.
3. **Keep Generated Code Mechanical & Proofs Modular**:
   - Generate `Projects/<P>/Code/*.lean` with `oss-proof c2lean`. Do not hand-edit translated C bodies to work around proof difficulties.
   - Keep all internal function summaries inside `Projects/<P>/Proof/` (0 TCB). Only public API entry points (for CLI verification, `main`) carry DSL contracts.
4. **Run the Full Verification Gate Before Every Commit (Always Under `oss-proof watchdog` — Never Unbounded or Parallel Builds)**:
   Build one project target at a time (`lakefile.toml` enforces `-M 3072 -j 2` per `lean` worker and `warningAsError = true` natively). On Linux hosts (especially inside agent sessions), **do NOT rely on `systemd-run --user --scope`** — it shares `user@.service` memory pressure with the host/agent runtime, defaults to `OOMPolicy=continue`, and does not guard host `MemAvailable`. Instead, **always** wrap `lake build`, `lake test`, `cproof`, and heavy `cargo`/`clang` commands with the pure-`std` process-tree watchdog `oss-proof watchdog` (which enforces aggregate tree `VmRSS + VmSwap`, a host `MemAvailable` safety floor, wall-clock timeout, and full process-group `SIGKILL` with `PR_SET_PDEATHSIG`):
   - Keep the release CLI built first (`RUSTFLAGS="-D warnings" cargo build --release --manifest-path tools/Cargo.toml -j 2`).
   - Build **one target at a time** with `LEAN_NUM_THREADS=2` (use `LEAN_NUM_THREADS=1` right after editing foundational `Core/` or `Semantics/` files that invalidate many downstream modules).
   - **Never** run concurrent `lake build`, `lake test`, or `cargo build` commands across parallel subagents; serialize heavy builds through a single watchdog-guarded invocation:
   ```bash
   ./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
     env LEAN_NUM_THREADS=2 lake build DemoCli
   ./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
     env LEAN_NUM_THREADS=2 lake build Curl
   ./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
     env LEAN_NUM_THREADS=2 lake test
   ./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
     env LEAN_NUM_THREADS=2 lake test -- diff
   ```
5. **Maintainability & Code Hygiene**:
   - Mandatory invariants: **0 `sorry`**, **0 custom `axiom`**, **0 warnings**, **pure C11 kernel TCB ≤ 2,000 LOC**, **0 dead code**, accurate documentation, never touch untracked user files, and never rewrite pushed git history.

---

## 5. Strict Upstream Memory-Bug & Patch Policy

When verification or testing uncovers a candidate bug in upstream `curl` (or another verified C codebase):

1. **Memory issues only, directly reproducible via `curl` in Release mode**:
   - Pursue **genuine memory-safety issues only** (OOB read/write, UAF, double/invalid free, stack overflow, uninitialized memory read, memory leak, or sanitizer-caught C UB).
   - Every upstream issue MUST be **directly reproducible through the `curl` CLI binary** (no synthetic internal-API harnesses) and MUST trigger **ASan / UBSan / LSan in Release mode** (e.g., `-O2 -DNDEBUG -fsanitize=address,undefined` without `DEBUGBUILD` or `DEBUGASSERT`).
   - If a finding does not trigger ASan/UBSan/LSan in Release mode through `curl` directly, do **not** reproduce, report, or patch it.
2. **Original patch format & commit message only (no new markdown)**:
   - Follow the upstream project's original coding style and patch format (`git format-patch` / upstream conventions).
   - Place the exact reproduce command (`curl ...`) and Release-mode sanitizer output directly in the commit message.
   - Do **not** create new markdown files for bug reports, advisories, or patches.

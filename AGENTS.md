# Working in c-proof (`oss-proof`)

`c-proof` is a Lean 4 formal memory-safety verification framework for C programs mechanically translated into `Core.IR` via `oss-proof c2lean --core`. It uses a single unified C-DSL contract mechanism (`requires` / `modifies` / `ensures`) applicable both to whole-program `main(argc, argv)` safety (such as the `curl` CLI) and to standalone library APIs.

## Architectural Rules (Strictly Enforced by `make check-arch`)

The framework enforces an **opaque program-logic abstraction barrier** between operational C semantics and upper-level program proofs:

1. **Physical Dependency Inversion (Opaque Barrier)**:
   - `lean/Core/`: stable syntax (`AST`, `CoreIR`, `TypeLayout`, `Contract`, `EmitC`, `DSL`). Never imports `Semantics/` or `Logic/`.
   - `lean/Semantics/`: operational semantics (`Mem`, `Value`, `Step`, `OS`, executable `Exec` + Litmus suite). Imports only `Core/`.
   - `lean/Logic/Interface/`: public opaque program logic (`SpecVocab`, `SepAlg` memory axioms, `WPRules`, `LibcAxioms`, `Refine`, proof-producing pure-math `VCGen`, stable `@[c_*]` simp sets). Imports only `Core/` — **NEVER `Semantics/` or `Logic/Soundness/`**.
   - `lean/Logic/Soundness/`: the **only** bridge layer allowed to import both `Semantics/` and `Logic/Interface/` + `Spec/`. Proves local soundness of memory axioms, WP rules, OS axioms, VCGen, and `Adequacy`.
   - `lean/Spec/`: minimal TCB unified `ContractSafety` statement over `Core/` and `Semantics/`.
   - `lean/Projects/<Name>/`:
     - `Code/`: C translations with DSL contracts (`requires` / `modifies` / `ensures`). **Never imports `Semantics/` or `Logic/Soundness/`.**
     - `Math/`: pure mathematical models & invariants (Stage 2 of refinement). **Never imports `Core/`, `Semantics/`, `Logic/`, or `Spec/`.**
     - `Proof/`: parameterized over `Logic.Interface` (Stage 1 refinement + VC discharge). **Never imports `Semantics/` or `Logic/Soundness/`.**
     - `FinalTheorem.lean`: tiny (~20 LOC) assembly instantiating `Logic.Soundness` + `Adequacy` to yield `Spec.ContractSafety`.
2. **Pure Math Proof Engine**:
   - No MetaM symbolic execution over operational small-step continuations.
   - Automation lives in `Logic/Interface/` as pure mathematical functions (reflective AC frame cancellation, proof-producing VC generation) backed by pure soundness theorems; upper proofs discharge pure mathematical goals (`Int`, `Nat`, `BitVec`, `List UInt8`, pure predicates).
3. **Executable Semantics & Differential Testing First**:
   - Before scaling proofs, validate every semantic rule and bug fix in `Semantics/Exec` against Clang ASan/UBSan and the UB Litmus suite (`make test-sem`).
4. **Unified DSL Contracts & Objective Patching**:
   - Public safety contracts are written directly on `c_fn` declarations via DSL `requires` / `modifies` / `ensures` (for whole-program `main` proofs, only `main` carries a DSL contract; internal function summaries stay inside `Proof/` with 0 TCB).
   - Never add speculative or misuse upstream patches; patch upstream C code only for verified reachable vulnerabilities with reproducers, and re-translate cleanly via `c2lean --core`.

## Memory & Concurrency Guard

- **Never run bare `lake build`, `lake exe`, `leanchecker`, `con-leche`, or `cargo build` directly.**
- Always run heavy commands through [`scripts/memguard.sh`](scripts/memguard.sh) (or `Makefile` targets, which invoke it automatically).
- Build and check one project at a time (`make build P=DemoCli`, `make check P=DemoCli`).
- No `sorry`, no custom `axiom`, no compiler warnings (`--wfail`), and never rewrite pushed git history.

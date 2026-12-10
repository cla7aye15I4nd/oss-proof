# Trusted Computing Base (`TCB/`)

**Every trusted line of code in this repository lives inside `TCB/`.**
Everything outside `TCB/` (`lean/`, `tools/`, `tests/`, `projects/`, `patches/`) is **0 TCB**:
proofs, tactics, Iris separation logic, generated C code, and test runners are all checked by
the Lean 4 kernel against the definitions in `TCB/`.

## Contents

| Directory | Role | Audited by |
|---|---|---|
| `TCB/Core/` | LP64 types, Core-IR AST (`Core.IR`), contract AST (`Core.Contract`), TU linker (plus zero-TCB `Core.Notation` contract sugar, elaborated away before kernel checking) | `cproof check-tcb` (Kernel TCB ≤ 5,000 LOC) |
| `TCB/Semantics/` | Pure total C2y operational semantics (`Semantics.step`) + `Oracle` | `cproof check-tcb` (Kernel TCB ≤ 5,000 LOC) + `tests/*.c` & Cerberus differential suite |
| `TCB/Spec/` | Unified `ContractSafety` theorem statement | `cproof check-tcb` (Kernel TCB ≤ 5,000 LOC) |
| `TCB/CoreLoader/` | Single-source-of-truth `.olean` loader (`core_tu` builder + `exprToTU` extractor) | `cproof check-json-eq` (lossless roundtrip) |
| `TCB/Libc/` | Executable POSIX / C11 / Linux syscall & allocator model (`Libc.call`) | `cproof check-tcb` (Libc TCB) + `curl` `runtests.pl` differential suite |
| `TCB/c2lean/` | Pure-`std` Rust Clang-AST → Core-IR compiler | `cproof check-tcb` (Compiler TCB) + Rust unit tests + Cerberus differential suite |

## Enforced Invariants (`lake test`)

1. **Zero external dependencies in `TCB/`:** `TCB/Core`, `TCB/CoreLoader`, `TCB/Semantics`,
   `TCB/Spec`, and `TCB/Libc` are mechanically forbidden from importing `Iris`, `Batteries`, `Qq`,
   `Logic`, `Tests`, or any project (`cproof check-arch`). `TCB/c2lean/` uses pure Rust `std` only.
2. **Kernel TCB ≤ 5,000 LOC:** mechanically enforced on every `lake test`.
3. **Standard axioms only:** every verified theorem depends solely on Lean's standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom `axiom`.

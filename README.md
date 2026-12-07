# c-proof

A Lean 4 formal verification framework for proving C programs free of memory-safety vulnerabilities and undefined behavior, via mechanical Clang-to-`Core.IR` translation (`oss-proof c2lean --core`) and executable Lean-vs-Clang differential testing.

## Architecture

- **`lean/Core/`**: C surface AST, explicit Core-IR, `requires`/`modifies`/`ensures` DSL contract syntax, and C printer (`EmitC`).
- **`lean/Semantics/`**: Layered operational semantics (`Mem` with subobject bounds, allocator domains & stack depth; `Value` with exact bit-vectors & IEEE-754 float bounds; `Step` with TU-scoped linkage, strict function-pointer signatures & unsequenced-access checking; `OS` adversarial POSIX/libc model; executable `Exec` interpreter for differential testing).
- **`lean/Logic/Interface/`**: Opaque program-logic barrier — algebraic memory axioms (`SepAlg`), structured `WP` rules, two-stage refinement (`Refine`), and pure-math reflective/proof-producing `VCGen`. Zero imports of `Semantics/`.
- **`lean/Logic/Soundness/`**: Local soundness proofs connecting `Semantics/` to `Logic/Interface/` and proving `Adequacy` into `Spec/ContractSafety.lean`.
- **`lean/Spec/`**: Minimal unified `ContractSafety` statement for arbitrary DSL-annotated C functions (including whole-program `main(argc, argv)` safety).
- **`lean/Projects/`**:
  - `DemoCli/`: end-to-end reference executable verifying `main(argc, argv)` via DSL contracts, pure-math refinement, and barrier stress tests.
  - `Curl/`: `curl` CLI `main(argc, argv)` vulnerability-freedom verification (starting with Profile 0: Linux x86-64 static HTTP/1.1 CLI).

## Commands

All builds run under [`scripts/memguard.sh`](scripts/memguard.sh):

```bash
make framework            # Build Core, Semantics, Spec, Logic, Tool, cproof (--wfail)
make check-arch           # Enforce opaque barrier import DAG on .olean modules
make test-sem             # Run executable semantics & UB Litmus suite
make build P=DemoCli      # Build a single project
make check P=DemoCli      # Build + architecture audit + semantics tests + TCB audit
make tools                # Build pure-std Rust CLI (c2lean)
```

# zlib-lean

**Modernized, C-like Lean 4 source and Verus-style safety specification of patched zlib (`1.4.0.1-motley`), byte-for-byte identical to compiled C across all 15 translation units.**

The repository targets the default x86-64 LP64 static library build defined in [patches/pins.json](patches/pins.json) (`zlib` commit `617e19a8` + [`patches/zlib.patch`](patches/zlib.patch), six fixes found during the proof). Rather than maintaining separate Lean models and C differential test suites, every zlib C unit is written directly in a thin C-like Lean 4 macro DSL ([lean/C99/DSL/](lean/C99/DSL)), elaborated to a single C99 AST ([lean/C99/AST.lean](lean/C99/AST.lean)) shared between small-step C99 operational semantics ([lean/C99/Semantics.lean](lean/C99/Semantics.lean)) and a 335-LOC 1-to-1 C printer ([lean/C99/EmitC.lean](lean/C99/EmitC.lean)).

Every one of the **86 documented public APIs** in `zlib.h` carries an embedded Verus-style `requires` / `modifies` / `ensures` safety contract directly on its `c_fn` definition in `lean/Zlib/*.lean`, aggregated into [Zlib.allContracts](lean/Zlib.lean#L47) and [Goal.libz_safety](lean/Zlib/Spec/Safety.lean#L179).

**The goal is proved.** [`Zlib.Proof.LibzAsm.libz_safety : Zlib.Spec.Goal.libz_safety`](lean/Zlib/Proof/Libz/FinalTheorem.lean) holds with no hypotheses: every one of the 86 contracts is memory safe (no undefined behaviour of the C99 model, bounded termination under a read budget, frame and leak freedom) for every client that respects the contracts. The proof depends only on `propext`, `Classical.choice` and `Quot.sound`, contains no `sorry`, and is replayed in a fresh Lean kernel by `make check`. One checked `example` per contract is in the ledgers [`Libz/Asm*.lean`](lean/Zlib/Proof/Libz/Asm.lean) and [`Libz/FinalLedger.lean`](lean/Zlib/Proof/Libz/FinalLedger.lean).

## Architecture at a Glance

```mermaid
flowchart LR
    Src["Zlib/*.lean\n(C-like DSL + Verus c_fn contracts)"] --> Elab["C99/DSL/\n(Macro expander & Verus contract elab)"]
    Elab --> AST["C99.TU / Prog\n(Single C99 AST representation)"]
    Elab --> Contracts["Zlib.allContracts\n(86 Prop contracts)"]
    AST --> Sem["C99.Semantics\n(Small-step LP64 semantics + safety-only Libc/Mem)"]
    AST --> EmitC["C99.EmitC (350 LOC)\n(1-to-1 C99 printer)"]
    Contracts --> Spec["Zlib.Spec.Goal.libz_safety\n(lean/Zlib/Spec/Safety.lean)"]
    Spec --> Proof["Zlib.Proof.LibzAsm.libz_safety\n(lean/Zlib/Proof, kernel-checked)"]
    Sem --> Spec
    EmitC --> Clang["Clang & CompCert C compilation"]
    Clang --> Eq["Byte-for-byte identity vs patched zlib\n(15/15 .o & libz.a, 10 ABI structs)"]
```

| Layer | Purpose | Key Files |
| --- | --- | --- |
| **Core C99 TCB (2,238 LOC)** | Zlib-agnostic LP64 C99 AST, byte-block memory, safety-only POSIX/libc, small-step semantics, 1-to-1 C printer | [AST.lean](lean/C99/AST.lean) · [Mem.lean](lean/C99/Mem.lean) · [Libc.lean](lean/C99/Libc.lean) · [Semantics.lean](lean/C99/Semantics.lean) · [EmitC.lean](lean/C99/EmitC.lean) |
| **C-like DSL + Verus Interface** | C99 parser/macros/elaborator erasing Verus `requires`/`modifies`/`ensures` clauses from C output | [Contract.lean](lean/C99/DSL/Contract.lean) · [Syntax.lean](lean/C99/DSL/Syntax.lean) · [Macro.lean](lean/C99/DSL/Macro.lean) · [Elab.lean](lean/C99/DSL/Elab.lean) |
| **Patched zlib in Lean** | All 4 shared ABI headers, 3 static tables, and all 15 C translation units with 86 Verus contracts | [Headers/Common.lean](lean/Zlib/Headers/Common.lean) · [Tables/](lean/Zlib/Tables) · [Zlib.lean](lean/Zlib.lean) |
| **Safety-Only Spec (493 LOC)** | Client handle view, buffer/ownership predicates, and top-level `Goal.libz_safety` target | [Memory.lean](lean/Zlib/Spec/Memory.lean) · [Safety.lean](lean/Zlib/Spec/Safety.lean) |
| **Proof (about 575k LOC)** | Invariants, frozen internal specs, one proof chain per function, the per-contract ledgers and the final theorem | [Invariant.lean](lean/Zlib/Proof/Core/Invariant.lean) · [FrozenSpecs.lean](lean/Zlib/Proof/Core/FrozenSpecs.lean) · [LibzFinalTheorem.lean](lean/Zlib/Proof/Libz/FinalTheorem.lean) |
| **Binary Equality & Audits** | 15/15 object/archive byte comparison, ABI `_Static_assert` verification, API coverage, kernel axiom & TCB hygiene | [lean/Main.lean](lean/Main.lean) · [verify.sh](scripts/verify.sh) |

For detailed module responsibilities and design rationale, see [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md). For safety scope, Trusted Computing Base limits, and C17 UB exceptions, see [docs/SAFETY.md](docs/SAFETY.md).

## Commands

Requires Git, Make, Clang (`clang-18` + `llvm-18` on Linux for the pinned archive comparison), and the Lean toolchain in [lean-toolchain](lean-toolchain). Zero Python dependencies.

```sh
git clone --recurse-submodules https://github.com/cla7aye15I4nd/zlib-lean
cd zlib-lean
make build && make check && make binary-equal    # and optionally: make check-external
```

| Command | Evidence |
| --- | --- |
| `make build` | Builds the C99 model, the C-like zlib sources, the specification, the whole proof (the import closure of `Zlib.Proof`, ending in `libz_safety`) and the C emitter `lean2c`. Warnings are errors. |
| `make check` | After `make build`: 86/86 contracts and 95/95 exports match the patched `zlib.h`; the trusted-base audit (Core TCB ≤ 2,300 LOC, `lean/Zlib/Spec/` ≤ 500 LOC, no zlib identifier in the Core TCB, no `sorry`, only the three standard axioms reachable from any declaration); and a replay of the whole proof in a fresh Lean kernel (`leanchecker --fresh Zlib.Proof`). |
| `make check-external` | After `make build`: [con-leche](https://github.com/leanprover/con-leche), an independent Lean checker that comes with a machine-checked proof that it never accepts a proof of `False`, re-checks `libz_safety` and every declaration it depends on, reading the compiled `.olean` files. The con-leche commit is pinned in [patches/pins.json](patches/pins.json). Its `.olean` parser, the Lean compiler and runtime remain trusted. |
| `make binary-equal` | Emits the C sources, checks 10 ABI struct layouts (163 fields) by `_Static_assert`, compiles all 15 units and compares every `.o` and `libz.a` byte for byte with patched zlib ([verify.sh](scripts/verify.sh)). Needs only the emitter, not the proof. `MODE=pinned` uses the pinned Linux `clang-18` toolchain, `MODE=compcert` uses CompCert. |

`lake exe lean2c emit <dir>` writes the standalone C headers and the 15 translation units; `scripts/verify.sh reference <dir>` reconstructs the pinned, patched reference tree. CI ([ci.yml](.github/workflows/ci.yml)) runs `make build` and `make check` in one job, `make check-external` in a second job that reuses the first job's build, and the byte-for-byte comparisons in a third.

## Provenance & License

The upstream zlib commit and the SHA-256 digest of the patch are recorded in [patches/pins.json](patches/pins.json); modified zlib sources retain [patches/ZLIB-LICENSE](patches/ZLIB-LICENSE).

# How it works

One source, two readings. Each zlib C file is written once, in a C-like language embedded in Lean. That text is read both as a program with a formal semantics (what the proof is about) and as C to print and compile (what is compared with zlib's own binaries).

```
lean/Zlib/*.lean ──elaborate──▶ C99 syntax tree ──┬─▶ semantics ──▶ specification ──▶ proof
   (C-like source                                 │
    with contracts)                               └─▶ C printer ──▶ clang ──▶ same bytes as zlib
```

## 1. The source

[`lean/Zlib/`](../lean/Zlib.lean) has one file per zlib C file (15 translation units), the shared headers ([`Headers/Common.lean`](../lean/Zlib/Headers/Common.lean)) and the static tables ([`Tables/`](../lean/Zlib/Tables)). The code looks like the C it mirrors:

```c
c_fn int ZEXPORT inflateEnd(z_streamp strm)
  requires stream_alive(strm, STREAM_INFLATE);
  modifies strm;
{ ... }
```

`requires` / `modifies` / `ensures` on a public function form its contract. Contracts are collected into `Zlib.allContracts` and are erased from the program: they never reach the semantics or the printed C.

The surface language is [`lean/C99/DSL/`](../lean/C99/DSL.lean): a C grammar ([`Syntax.lean`](../lean/C99/DSL/Syntax.lean)), C-preprocessor-style macros ([`Macro.lean`](../lean/C99/DSL/Macro.lean)), and the elaborator ([`Elab.lean`](../lean/C99/DSL/Elab.lean)) that turns each function into a `C99.FnDef`.

## 2. The model

[`lean/C99/`](../lean/C99.lean) is the trusted core and knows nothing about zlib.

| File | Lines | Content |
| --- | ---: | --- |
| [`AST.lean`](../lean/C99/AST.lean) | 430 | C types with LP64 sizes and layouts, expressions, statements, translation units |
| [`Mem.lean`](../lean/C99/Mem.lean) | 222 | memory as blocks of bytes; a byte is a value, a pointer fragment, or undefined |
| [`Libc.lean`](../lean/C99/Libc.lean) | 229 | what safety needs of libc and POSIX (`malloc`, `memcpy`, `read`, `write`, …) |
| [`Semantics.lean`](../lean/C99/Semantics.lean) | 1,002 | small-step semantics; `Safe` (never reaches undefined behaviour), `TerminatesSafely` |
| [`EmitC.lean`](../lean/C99/EmitC.lean) | 350 | prints the syntax tree as C, one to one |

## 3. The statement

[`lean/Zlib/Spec/Safety.lean`](../lean/Zlib/Spec/Safety.lean#L179) states `Goal.libz_safety`: every public contract is safe, terminating and frame-respecting for every well-behaved client. [`Memory.lean`](../lean/Zlib/Spec/Memory.lean) holds the predicates contracts are written with (readable, writable, owned, alive stream). See [SAFETY.md](SAFETY.md) for the exact claim.

## 4. The proof

[`lean/Zlib/Proof/`](../lean/Zlib/Proof.lean), about 570,000 lines, organised by component.

- **Framework** ([`lean/C99/Proof/`](../lean/C99/Proof.lean)): a verification-condition generator. Given a function, a pre/post pair for it and for each function it calls, and loop invariants, it produces the facts to prove, with a soundness theorem connecting them to the semantics.
- **Shared definitions** ([`Core/`](../lean/Zlib/Proof/Core/Invariant.lean)): the invariant every stream and `gzFile` satisfies between calls ([`Invariant.lean`](../lean/Zlib/Proof/Core/Invariant.lean)) and the pre/post pair of each internal function ([`FrozenSpecs.lean`](../lean/Zlib/Proof/Core/FrozenSpecs.lean)). Proofs of different functions meet only through these.
- **One chain per function** (`Inflate/`, `Infback/`, `Inftrees/`, `Inffast/`, `Deflate/`, `Trees/`, `Gzread/`, `Gzwrite/`, `Gzlib/`, …): each proves its function against its pre/post pair, assuming the pairs of its callees. `Math/` holds the arithmetic behind buffer bounds (Huffman code lengths, header sizes).
- **Assembly** ([`Libz/`](../lean/Zlib/Proof/Libz/FinalTheorem.lean)): the per-function results are combined into the goal. [`FinalLedger.lean`](../lean/Zlib/Proof/Libz/FinalLedger.lean) and the `Asm*.lean` files hold one checked line per public function; [`FinalTheorem.lean`](../lean/Zlib/Proof/Libz/FinalTheorem.lean) is the result.

[`lean/Zlib/Proof.lean`](../lean/Zlib/Proof.lean) imports the final theorem, so building or checking `Zlib.Proof` covers everything.

## 5. The checks

| Command | Does |
| --- | --- |
| `make build` | compiles everything, warnings as errors |
| `make check` | `lean2c check-api` (contracts and exports match patched `zlib.h`), `lean2c check-tcb` (size limits of the trusted files, no zlib identifier in the model, no `sorry`, only standard axioms reachable), `leanchecker --fresh Zlib.Proof` (replay in a fresh kernel) |
| `make check-external` | fetches and builds con-leche at the pinned commit and has it check `libz_safety` with everything it depends on |
| `make binary-equal` | `lean2c emit` prints the C; [`scripts/verify.sh`](../scripts/verify.sh) fetches zlib at the pinned commit, applies [`patches/zlib.patch`](../patches/zlib.patch), compiles both trees with the same flags and compares all 15 object files and `libz.a` byte for byte, after checking struct layouts with `_Static_assert` |

[`lean/Main.lean`](../lean/Main.lean) is the `lean2c` tool. All pinned versions are in the `[pins]` table of [`lakefile.toml`](../lakefile.toml).

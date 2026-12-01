# How it works

Two layers. `lean/framework/C99` is a library for verifying C code and knows nothing about any project. `lean/projects/` holds what is verified with it: zlib, and a two-function example that doubles as a template.

One source, two readings. A C file is written once, in a C-like language embedded in Lean. That text is read both as a program with a formal semantics (what the proof is about) and as C to print and compile (what is compared with the original's binaries).

```
Code/*.c.lean ──elaborate──▶ C syntax tree ──┬─▶ semantics ──▶ statement ──▶ proof
 (C-like source                              │
  with contracts)                            └─▶ C printer ──▶ clang ──▶ same bytes as the original
```

## 1. The framework: `lean/framework`

Three libraries. `Machine` is what a program runs on. `C99` is a language on that machine: what a program means and how its contracts are written. `VCGen` is one way of proving things about it. Each depends only on the ones before it, so the machine can carry another language, the language can be read, printed and compared without any proof machinery, and another proof engine can be added next to this one.

**`Machine`**, shared by every language and engine

| Part | Lines | Content |
| --- | ---: | --- |
| [`Int.lean`](../lean/framework/Machine/Int.lean) | 40 | fixed-width integers: width, signedness, range |
| [`Mem.lean`](../lean/framework/Machine/Mem.lean) | 222 | memory as blocks of bytes; a byte is a value, a pointer fragment, or undefined |
| [`Libc.lean`](../lean/framework/Machine/Libc.lean) | 229 | values, the OS state, and what safety needs of libc and POSIX (`malloc`, `memcpy`, `read`, `write`, …) |

**`C99`**, the language

| Part | Lines | Content |
| --- | ---: | --- |
| [`AST.lean`](../lean/framework/C99/AST.lean) | 420 | C types with LP64 sizes and layouts, expressions, statements, translation units |
| [`Semantics.lean`](../lean/framework/C99/Semantics.lean) | 1,005 | small-step semantics; `Safe` (never reaches undefined behaviour), `TerminatesSafely` |
| [`EmitC.lean`](../lean/framework/C99/EmitC.lean) | 350 | prints the syntax tree as C, one to one |
| [`Spec.lean`](../lean/framework/C99/Spec.lean), [`Contract.lean`](../lean/framework/C99/Contract.lean) | 156 | the words contracts and statements are written in: readable, writable, frame preserved, no leak, the state that calls a function; the contract record |
| [`DSL/`](../lean/framework/C99/DSL.lean) | 2,600 | the C-like surface language: grammar, C-preprocessor-style macros, elaborator |
| [`Proof/`](../lean/framework/C99/Proof.lean) | 2,800 | lemmas about the semantics that any proof engine builds on: memory and representation facts, and the terminating weakest precondition `WPTerm` with its step and loop rules |
| [`Tool.lean`](../lean/framework/C99/Tool.lean) | 500 | what a project's command-line tool is made of: C emission, layout assertions, API comparison, trusted-base audit |

The machine, and the first four rows of `C99`, are what a proof's reader has to trust. The rest is checked or irrelevant to trust: the surface language only produces syntax trees (and the printed C is compared with the original), the lemmas are proved, the tool only reports.

**`VCGen`**, the proof engine ([`VCGen.lean`](../lean/framework/VCGen.lean), 27,000 lines): a verification-condition generator with a soundness theorem against the semantics ([`Core`](../lean/framework/VCGen/Core.lean)), predicates for local buffers, structs and a symbolic heap, and [`Call.lean`](../lean/framework/VCGen/Call.lean), which turns a discharged function VC into safety of a call.

**The layers, and the rule that keeps them apart**

```
Machine ─▶ C99 model ─▶ Spec, Contract ─▶ DSL ─▶ a project's Code, Contract.lean, Safety.lean
               │                                          ▲ what a reader reads
               └─▶ C99.Proof ─▶ VCGen ─▶ a project's Proof/ ▲ what the machine checks
```

`Machine` imports no language and no engine. A project's code, contracts and statement, and the surface language itself, never import `C99.Proof`, `VCGen` or a project's `Proof/`. `make check` enforces this.

## 2. A project: `lean/projects/<Name>`

| Path | Content |
| --- | --- |
| `Code/<file>.c.lean` | one file per original C file, under its original name; each public function carries its contract |
| `Contract.lean` | the project's own contract words, on top of `C99.Spec` |
| `Safety.lean` | the statement: what is proved about the whole library |
| `Proof/`, `Proof.lean` | the proof; `Proof.lean` imports all of it |
| `Tool.lean` | the project's command-line tool, `lake exe <name>` |
| `../<Name>.lean` | the list of translation units and the list of contracts |

A function in `Code/` looks like the C it mirrors:

```c
c_fn int ZEXPORT inflateEnd(z_streamp strm)
  requires stream_alive(strm, STREAM_INFLATE);
  modifies strm;
{ ... }
```

`requires` / `modifies` / `ensures` form the contract. Contracts are collected into a list (`Zlib.allContracts`) and erased from the program: they never reach the semantics or the printed C.

## 3. zlib

[`lean/projects/Zlib/Code/`](../lean/projects/Zlib.lean): 15 translation units (`inflate.c.lean`, `deflate.c.lean`, …), the generated tables `crc32.h.lean`, `inffixed.h.lean`, `trees.h.lean`, and [`abi.h.lean`](../lean/projects/Zlib/Code/abi.h.lean) with the struct and constant declarations of zlib's headers.

[`Safety.lean`](../lean/projects/Zlib/Safety.lean#L156) states `Goal.libz_safety`: every public contract is safe, terminating and frame-respecting for every well-behaved client. [`Contract.lean`](../lean/projects/Zlib/Contract.lean) adds zlib's words (alive stream, open `gzFile`). See [SAFETY.md](SAFETY.md) for the exact claim.

[`Proof/`](../lean/projects/Zlib/Proof.lean), about 570,000 lines, by component:

- **Shared definitions** ([`Core/`](../lean/projects/Zlib/Proof/Core/Invariant.lean)): the invariant every stream and `gzFile` satisfies between calls ([`Invariant.lean`](../lean/projects/Zlib/Proof/Core/Invariant.lean)) and the pre/post pair of each internal function ([`FrozenSpecs.lean`](../lean/projects/Zlib/Proof/Core/FrozenSpecs.lean)). Proofs of different functions meet only through these.
- **One chain per function** (`Inflate/`, `Infback/`, `Inftrees/`, `Inffast/`, `Deflate/`, `Trees/`, `Gzread/`, `Gzwrite/`, `Gzlib/`, …): each proves its function against its pre/post pair, assuming the pairs of its callees. `Math/` holds the arithmetic behind buffer bounds (Huffman code lengths, header sizes).
- **Assembly** ([`Libz/`](../lean/projects/Zlib/Proof/Libz/FinalTheorem.lean)): the per-function results are combined into the goal. [`FinalLedger.lean`](../lean/projects/Zlib/Proof/Libz/FinalLedger.lean) and the `Asm*.lean` files hold one checked line per public function; [`FinalTheorem.lean`](../lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) is the result.

Known debt: zlib's proof carries its own, zlib-specific version of the bridge in [`VCGen/Call.lean`](../lean/framework/VCGen/Call.lean), in [`Core/ProgSpec.lean`](../lean/projects/Zlib/Proof/Core/ProgSpec.lean) and [`Core/VCGenBridge.lean`](../lean/projects/Zlib/Proof/Core/VCGenBridge.lean).

## 4. The example

[`lean/projects/Example`](../lean/projects/Example.lean) is the smallest complete project: [`bytes.c`](../lean/projects/Example/upstream/bytes.c) (a maximum and a byte-fill loop), its [translation with contracts](../lean/projects/Example/Code/bytes.c.lean), a [50-line statement](../lean/projects/Example/Safety.lean) under strict C17 pointer rules, and a [370-line proof](../lean/projects/Example/Proof.lean). It imports nothing from zlib, and every check below runs on it too.

## 5. The checks

Every part builds and checks on its own. `P` names the projects (default: all); a project is "proved" once it has a `Proof.lean`.

| Command | Does |
| --- | --- |
| `make framework` | compiles Machine, C99, VCGen and SepLogic with warnings as errors |
| `make build [P=…]` | compiles the code, statement, tool and available proof root for each project |
| `make check [P=…]` | for each proved project: `lake exe <project> check-tcb` (the layering rules, size limits of the trusted files, no project identifier in them, no `sorry`, only standard axioms reachable, and the project's theorem states its goal) and `leanchecker --fresh` (replay of the proof in a fresh kernel). Projects with a partial proof root run `check-partial` and replay that root. zlib also checks its contracts and exports against patched `zlib.h` |
| `make check-external [P=…]` | fetches and builds con-leche at the pinned commit and has it check each proved project's theorem with everything it depends on |
| `make binary-equal [P=…]` | `lake exe <project> emit` prints the C; [`scripts/verify.sh`](../scripts/verify.sh) fetches the upstream at the pinned commit, applies the project's patch, compiles both trees with the same flags and compares the object files byte for byte. For zlib also `libz.a`, after checking struct layouts with `_Static_assert` |

Each project has its own tool, `lake exe <project>`, defined by its `Tool.lean`; building it needs the project's code and statement, not its proof. All pinned versions are in [`lakefile.toml`](../lakefile.toml): tools in `[pins]`, each library in `[upstream.<name>]`.

CI ([ci.yml](../.github/workflows/ci.yml)) has one job for the framework, then one job per project for build, gates and the independent checker, and one per project for the binary comparison. A project's job is skipped when neither the project nor anything it depends on changed since a run that passed.

## 6. Adding a project

Copy the example; it has every piece in its smallest form.

1. **Code.** Write each C file as `lean/projects/<Name>/Code/<file>.c.lean` between `c_tu_begin` and `c_tu_end`, with `c_spec_lib C99.Spec` so contracts can say `readable(p, n)`, `writable(p, n)` and so on. Put predicates of your own in `Contract.lean` and name them with `c_spec_pred`. List the translation units and contracts in `lean/projects/<Name>.lean`.
2. **Statement.** Write `Safety.lean`: for each contract, a call from `C99.Spec.callState` is `Safe`, `TerminatesSafely`, and meets the postcondition and frame. Choose the `PointerConfig` (the example uses strict C17) and the external functions.
3. **Proof.** Per function, discharge its verification condition (`vcFn`; loops take an invariant and a measure) and apply `WPTerm.callState_of_vcFn` from `VCGen.Call`. See [`Proof/Fill.lean`](../lean/projects/Example/Proof/Fill.lean).
4. **Register.** Add a `[[lean_lib]]` and a `[[lean_exe]]` to [`lakefile.toml`](../lakefile.toml), a `Tool.lean` with a `C99.Tool.Project` and a `main`, and the project's name to the two matrices in [ci.yml](../.github/workflows/ci.yml). The Makefile finds the project by its `Tool.lean` and its proof by its `Proof.lean`.
5. **Compare binaries.** For a real upstream, add an `[upstream.<name>]` table to [`lakefile.toml`](../lakefile.toml) (`url`, `commit`, optional `patch`, the covered `files`) and run `scripts/verify.sh binary --project <name>`: each covered file is compiled from the pinned tree and from the printed C, in every group, and the objects are compared (libpsl is the instance). Otherwise keep the reference C in `lean/projects/<Name>/upstream/`, as the example does. A library built by its own recipe (configure, archive) gets one in `scripts/verify.sh`, as zlib has.
6. **Before the proof.** A project without a proof sets `proofRoot := none` and `goal := none` in its audit: `lake exe <name> check-tcb` then audits the code and the statement and fails, saying nothing is proved. `make build` and `make binary-equal` cover it; A project can collect its checked results in `Proof/Partial.lean`. When that file exists, `make check` audits its dependencies and replays it in a fresh Lean kernel. Once `Proof.lean` exists, the same target selects the whole-library gate. The README lists it as translated, not as proved.

From another repository, depend on this one with Lake (`[[require]] name = "oss-proof"`, `git = …`) and import `C99.DSL`, `C99.Spec`, `VCGen`, `C99.Tool`; only the framework is built.

What the framework does not give you yet: a ready-made statement for libraries with state that lives across calls (zlib's invariant-carrying `ContractSafe` is in zlib's own `Safety.lean`), and contract syntax for byte contents (the example states "filled with `v`" as a predicate of its own).

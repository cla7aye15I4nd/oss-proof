# How it works

Two layers. `lean/framework/` is a project-agnostic framework for verifying C code. `lean/projects/` holds all 15 roadmap libraries (`zlib` proved in full, 14 additional roadmap libraries with translated and proved subsets) plus `Example`, a two-function template.

One source, two readings. A C file is written once, in a C-like language embedded in Lean. That text is read both as a program with a formal semantics (what the proof is about) and as C to print and compile (what is compared with the original's binaries).

```
Code/*.c.lean ──elaborate──▶ C syntax tree ──┬─▶ semantics ──▶ statement ──▶ proof
 (C-like source                              │
  with contracts)                            └─▶ C printer ──▶ clang ──▶ same bytes as the original
```

## 1. The framework: `lean/framework`

Four libraries. `Machine` is what a program runs on. `C99` is a language on that machine: what a program means and how its contracts are written. `VCGen` and `SepLogic` are independent proof engines over `C99.Proof`. Each depends only on the layers below it, so the machine can carry another language, the language can be read, printed and compared without any proof machinery, and proof engines can be developed or replaced with zero TCB changes.

**`Machine`**, shared by every language and engine

| Part | Lines | Content |
| --- | ---: | --- |
| [`Int.lean`](../lean/framework/Machine/Int.lean) | 42 | fixed-width integers: width, signedness, range |
| [`Mem.lean`](../lean/framework/Machine/Mem.lean) | 222 | untyped byte-array memory model (blocks of `.byte`, `.ptrFrag`, `.fnFrag`, `.undef`) |
| [`Libc.lean`](../lean/framework/Machine/Libc.lean) | 229 | values, the OS state, and what safety needs of libc and POSIX (`malloc`, `memcpy`, `read`, `write`, …) |

**`C99`**, the language

| Part | Lines | Content |
| --- | ---: | --- |
| [`BitField.lean`](../lean/framework/C99/BitField.lean) | 25 | x86-64 System V bit-field layout and bit extraction/replacement |
| [`AST.lean`](../lean/framework/C99/AST.lean) | 426 | C types with LP64 sizes and layouts, expressions, statements, translation units |
| [`Semantics.lean`](../lean/framework/C99/Semantics.lean) | 1,055 | small-step semantics; `Safe` (never reaches undefined behaviour), `TerminatesSafely` |
| [`Threads.lean`](../lean/framework/C99/Threads.lean) | 222 | small-step interleaving of `ThreadPool` cohorts over shared memory, redex-based byte-footprint tracking (`AccessFootprint`, `stepFootprint`, `extFootprint`), and ISO C11 §5.1.2.4 `HasDataRace` / `DRFSafe` |
| [`EmitC.lean`](../lean/framework/C99/EmitC.lean) | 355 | prints the syntax tree as C, one to one |
| [`Spec.lean`](../lean/framework/C99/Spec.lean), [`Contract.lean`](../lean/framework/C99/Contract.lean) | 156 | the words contracts and statements are written in: readable, writable, frame preserved, no leak, the state that calls a function; the contract record |
| [`DSL/`](../lean/framework/C99/DSL.lean) | 2,635 | the C-like surface language: grammar, C-preprocessor-style macros, elaborator |
| [`Proof/`](../lean/framework/C99/Proof.lean) | 4,386 | lemmas about the semantics that every proof engine builds on: memory and representation facts, thread-interleaving lemmas, and `WPTerm` |
| [`Tool.lean`](../lean/framework/C99/Tool.lean) | 568 | compiled Lean 4 CLI tooling for each project: C emission, layout assertions, API comparison, trusted-base audit |

The machine, and the first six rows of `C99`, are what a proof's reader has to trust. The rest is checked or irrelevant to trust: the surface language only produces syntax trees (and the printed C is compared with the original), the lemmas are proved, the tool only reports.

**`VCGen`**, the verification-condition generator ([`VCGen.lean`](../lean/framework/VCGen.lean), ~28,150 lines): a sound VC generator against the semantics ([`Core.lean`](../lean/framework/VCGen/Core.lean)), predicates for local buffers, structs and a symbolic heap, and [`Call.lean`](../lean/framework/VCGen/Call.lean), which turns a discharged function VC into safety of a call.

**`SepLogic`**, the separation-logic and automated proof engine ([`SepLogic.lean`](../lean/framework/SepLogic.lean), ~46,000 lines, **0 TCB**):
- **Concrete Hoare & Tiered Automation (`AutoSmall`, `AutoStruct`, `AutoWrap`, `AutoLoop`):** step-indexed safety, partial-heap Hoare triples, and automated proof tactics for Classes 0–3 (leaf functions, global/struct accessors, allocator/forwarding wrappers, and simple counted/C-string loops), driven in bottom-up SCC order by [`oss-proof proof-driver`](../tools/src/proof_driver/mod.rs) with Lean 4.36 `grind` / `bv_decide` backends.
- **Byte-Granular Fractional PCM & Complex-Function Verifier ([`SepLogic/PCM.lean`](../lean/framework/SepLogic/PCM.lean), ~11,860 lines):**
  - [`PCM/Core.lean`](../lean/framework/SepLogic/PCM/Core.lean) & [`PCM/Wand.lean`](../lean/framework/SepLogic/PCM/Wand.lean): canonical reduced-rational fractional permission Resource Algebra (`Frac ∈ (0, 1]`), byte-level `Heaplet` (`bytes`, `blockMeta`, `dealloc`), separating conjunction `∗`, magic wand `-∗`, and duplicable assertions.
  - [`PCM/Atoms.lean`](../lean/framework/SepLogic/PCM/Atoms.lean) & [`PCM/FrameSolver.lean`](../lean/framework/SepLogic/PCM/FrameSolver.lean): slice-splittable fractional `PointsToRaw`, `Uninit`, typed `PointsTo`, `4×u8 ↔ u32` word-braiding, union view switches, and a MetaM AC frame/cancel solver (`pcm_cancel`, `pcm_frame`, `pcm_pure`) with no heap-size atom cliff.
  - [`PCM/WP.lean`](../lean/framework/SepLogic/PCM/WP.lean): step-indexed postcondition-carrying `WP` and demonic terminating `WPTermSep`, direct adequacy theorems (`WP.adequacy_frame` without `withObserver`), Löb-inductive function specs, persistent first-class `FnPtr` indirect calls, `goto` stack-unwinding rules, and auto-framed loops/joins.
  - [`PCM/LayoutDerive.lean`](../lean/framework/SepLogic/PCM/LayoutDerive.lean), [`PCM/Predicates.lean`](../lean/framework/SepLogic/PCM/Predicates.lean) & [`PCM/DRF.lean`](../lean/framework/SepLogic/PCM/DRF.lean): multi-byte `BitFieldAt`, computable recursive `compileLayout` / `derive_c_layout` for nested structs, unions, embedded arrays, and `-∗` path borrowing (`s->sub.arr[i]`), reusable inductive predicates (`BigSep`, `LSeg`/`LList`, `GrowBuf`/`DynVec`, `RingBuf`), and the fractional-PCM-to-C11-DRF soundness bridge (`Heaplet.compat_covers_no_race`, `ThreadPool.pcm_cohort_drf_safe`).
  - [`PCM/Segment.lean`](../lean/framework/SepLogic/PCM/Segment.lean) & [`PCM/AutoSegment.lean`](../lean/framework/SepLogic/PCM/AutoSegment.lean): large function bodies. `SegValid` is the triple of a *segment* (some consecutive statements of a block, with a normal exit and declared abnormal exits `break` / `continue` / `return`), with frame, consequence, sequencing and a framed cut rule; a segment that is not proved yet is a hypothesis of the function's theorem. `pcm_big` runs a body with the single-step engine but merges the paths of every `if`/`switch` where the statement ends (anti-unification of the paths' assertions, the rest of the body proved once and bound by `JoinCut`, what a merge forgets kept as a `JoinFact` and re-opened on demand), so `k` consecutive branches cost `k` joins instead of `2^k` paths; `pcm_seg`, `pcm_upto_branch`, `pcm_cut` and `pcm_exit_cases` prove and use segments. Examples: [`PCM/SegmentTests.lean`](../lean/framework/SepLogic/PCM/SegmentTests.lean); on a library function, [`Curl/Proof/Ftplistparser.lean`](../lean/projects/Curl/Proof/Ftplistparser.lean) (`ftp_pl_get_permission`, nine consecutive `if` / `else if` chains, 91 125 paths, 24 joins).
  - [`PCM/AutoArith.lean`](../lean/framework/SepLogic/PCM/AutoArith.lean): the arithmetic side conditions of the stepper. C leaves signed overflow, an out-of-range shift and division by zero undefined, so every signed `+`, `-`, `*`, `/`, `%`, `<<` has to be shown defined. `pcm_bound` proves such a fact from the branch guards and the precondition in the context: it evaluates the integer kinds and hands `omega` the linear description of every conversion it meets (`x.toInt` against `x.toNat`, the wrap-around of `BitVec.ofInt`, C's truncating division against floor division, masks, shifts by a numeral); `pcm_arith_step` advances a goal that stands at such an operator. `pcm_run` is `pcm_big` with this step built in; it also closes a path whose hypotheses equate two different constructors of a value (`Val.null = Val.ptr b o` after a NULL test). Under `pcm_run` a large value that the stepper replaces by a fresh variable keeps its defining equation, so a later bound can still use it (`(ms % 1000) * 1000`). Where an operation cannot be shown defined, `pcm_explore` (`pcm_run` with `pcm_arith_split`) assumes the operation's condition, goes on, and leaves the other path open with the condition as `_hneed`; its report line `PCM_STUCK … need=…` is the arithmetic fact, under the guards of its path, that a precondition has to provide. Examples: [`PCM/AutoArithTests.lean`](../lean/framework/SepLogic/PCM/AutoArithTests.lean) and [`PCM/SegmentTests.lean`](../lean/framework/SepLogic/PCM/SegmentTests.lean), section 6f; on library functions, [`Curl/Proof/Progress.lean`](../lean/projects/Curl/Proof/Progress.lean) (`trspeed`: five signed operations, each defined by a guard or by the precondition) and [`Curl/Proof/Timediff.lean`](../lean/projects/Curl/Proof/Timediff.lean) (`curlx_mstotv`: a pointer that may be `NULL`, signed `/`, `%` and `*` for any `ms`, two stores merged at a join; each case is one `pcm_run`).
  - [`PCM/AutoCall.lean`](../lean/framework/SepLogic/PCM/AutoCall.lean): the call step. At a call `f(a₁, …, aₙ)` whose arguments are evaluated, `pcm_call_step` looks in the context for the callee's theorem `PCMFnValid prog cfg ext n "f" S`, makes the ghost of `S` a tuple of unknowns, converts the arguments (one `castVal` each), fixes the unknowns from the equations of the callee's precondition and from the atoms of the current assertion, lets the frame solver take the precondition's atoms out (the rest is the frame of the call) and proves the remaining pure facts; afterwards the assertion is the callee's postcondition and the frame, and a result that is canonical for an integer type is `.int k bv`. `pcm_run` has this step built in, so a caller whose callees are proved needs their theorems in the context and nothing else. A cell the callee asks for without its value (`PointsToAny`) is taken from a written cell (`PointsToRW`) of the caller; the same weakening lets paths that wrote a cell join with paths that did not, and closes a postcondition that hands a written cell back (`pcm_weaken_any`). The atoms of the callee's precondition that the caller's assertion does not hold are kept in `Call.missed` for the footprint inference. Examples: [`PCM/SegmentTests.lean`](../lean/framework/SepLogic/PCM/SegmentTests.lean), sections 6d (a call in a declaration, a call in a branch, a call after the join) and 6e.
  - [`PCM/AutoStepExt.lean`](../lean/framework/SepLogic/PCM/AutoStepExt.lean): steps the single-step engine has no rule for, as `pcm_step_ext`, which `pcm_run` tries before `pcm_step`. A member of a struct lvalue (`s.f`, `p->s.f`, as an lvalue or read from a cell at the member's offset; an array member decays to a pointer) from the `fieldLayout?` fact of the member; and `_Bool` objects (fields, locals, `*p`), which are owned as their one byte, `PointsTo … (.int .u8) (.int .u8 bv)` with `bv.toNat ≤ 1`, because the atoms hold scalars and `_Bool` is not a scalar kind; and a store after another store of the same full expression (`p->a = p->b = 0`), which must not conflict with it, when the two objects are scalars at disjoint offsets; and `p == q`, `p != q` on two pointers each of which is `NULL` or points into a block (the run goes on once with `p = q` and once with `p ≠ q`), and `p == 0`, `p != 0` with `NULL` written as the integer zero; and `++x`, `x++`, `--x`, `x--` on a cell owned for writing (`++p->n`), the sum shown defined by computation or, for a signed integer, by `pcm_arith` from the bounds in the context; and a comparison with a large numeral that is about to be tested (`if (uc < 55296)`, `uc < 55296 || …`), whose value gets a name before `pcm_step` splits on it, because the comparison of an unsigned value with a numeral unfolds once per unit of the numeral when it is reduced. Not covered: a struct-typed local accessed member by member, the increment of a pointer held in a cell. Examples: [`PCM/AutoStepExtTests.lean`](../lean/framework/SepLogic/PCM/AutoStepExtTests.lean).
  - [`PCM/AutoBitField.lean`](../lean/framework/SepLogic/PCM/AutoBitField.lean): bit-field members, as `pcm_step_bits`, which `pcm_run` tries where `pcm_step` fails. A bit-field that lies within one byte (`sh + w ≤ 8`) is owned as that byte, `PointsTo … (.int .u8) (.int .u8 x)`: the semantics reads and writes a bit-field through the bytes that contain it, and the bit-fields of one byte are views of one cell. A read (`p->f`, `s.f`, `p->s.f`) gives the field of `x` as an `int`; a store (`p->f = e`) is a read-modify-write, after which the cell holds a new byte `nb` with `nb = bfSet x sh w …`, so the other bits are kept and a later read of a neighbour reads them. Not covered: a bit-field that straddles a byte boundary, compound assignment and `++` / `--` on a bit-field, a store into a byte that is not initialised (the semantics rejects it), and, for a base type wider than 32 bits, a store of a value that is not a constant. Examples: [`PCM/AutoBitFieldTests.lean`](../lean/framework/SepLogic/PCM/AutoBitFieldTests.lean).
  - [`PCM/AutoIndex.lean`](../lean/framework/SepLogic/PCM/AutoIndex.lean): array elements at an index that is not a literal, as `pcm_step_index`, which `pcm_run` tries where `pcm_step` fails. A byte array is owned as a whole, `BlockInfo b bm ∗ BytesAt b o q bs` (the block's metadata bounds the address arithmetic), an array of wider scalars or of pointers as `ArrayAt tags b o q ty vs`; the pointer is at the offset the atom starts at, or is a global table. A read `a[i]` gives `bs[i]` (`vs[i]`), a store `a[i] = v` leaves the list with element `i` replaced; the bound `i < length` is proved from the context (a guard, a mask, a shift, a conversion from `unsigned char`, a precondition), and the step fails naming the bound when it is not. `sizeof` of an expression is stepped too (`sizeof(t) / sizeof(t[0])`). Not covered: a pointer into the middle of an owned slice, a store of a `char` element into `BytesAt`, `a[i] op= v` and `a[i]++`. Examples: [`PCM/AutoIndexTests.lean`](../lean/framework/SepLogic/PCM/AutoIndexTests.lean).
  - [`PCM/AutoBoolParam.lean`](../lean/framework/SepLogic/PCM/AutoBoolParam.lean): bodies with `_Bool` parameters. `PCMBodyValid.enter` wants every parameter of a scalar kind; `PCMBodyValid.enterB` also takes `_Bool` parameters, whose argument the call converts to the byte `.int .u8 c` with `c ≤ 1` and whose slot is a `StackSlot … (.int .u8) …`, the form the `_Bool` rules of `pcm_step_ext` read and write. `pcm_enter_ext` is `pcm_enter` for such a function (and `pcm_enter` itself for any other); the result is an ordinary `PCMBodyValid`, so a caller needs nothing new. Not covered: variadic functions, parameters that are neither scalars nor `_Bool`. Examples: [`PCM/AutoBoolParamTests.lean`](../lean/framework/SepLogic/PCM/AutoBoolParamTests.lean).
  - [`PCM/AutoInfer.lean`](../lean/framework/SepLogic/PCM/AutoInfer.lean): footprint inference for loop-free functions. The command `pcm_infer_fn f` runs `pcm_run` on the body of the `FnDef` `f` under a candidate specification, reads from each stuck step the atom the frame solver could not find, adds that cell to the footprint (a pointer parameter, the pointee of a pointer read from memory, a global or static variable; a read, a written or a write-only cell; for a member of a struct member, `p->s.f`, the cell at the sum of the offsets; for a `_Bool` object, its byte, assumed to hold 0 or 1 where it is read; for a bit-field within one byte, that byte; a `_Bool` parameter is its byte too) together with the layout and enumeration facts the step needs, and starts again; when no goal is left it prints the specification and its proof as Lean source, which checks as printed. The printed specification assumes every dereferenced pointer valid and distinct cells disjoint; its postcondition says the result is canonical and hands the footprint back (a cell that is only read as it was, any other cell without its value), or, where the body does not prove that, only that the result is canonical. It is a statement about the body, not a public contract. A function it cannot do ends in one line `PCM_INFER_FAILED fn=… at=… reason=…`; An arithmetic operation that the guards of the body do not show defined (a signed `+`, `*`, `++` that may overflow, a division) makes its condition part of the precondition when the condition is over the arguments and the values of the cells (the result line says `needs=<n>`); otherwise the reason of the failure gives the condition (`need=…`). A call of a function for which an inferred specification exists (a constant `<callee>_inferred_spec`) is stepped under the hypothesis that the callee meets it: the theorem takes `PCMFnValid … "<callee>" (<callee>_inferred_spec …)` as a hypothesis, the cells the callee asks for become cells of the caller, and the result line says `calls=<n>`. Examples: [`PCM/AutoInferTests.lean`](../lean/framework/SepLogic/PCM/AutoInferTests.lean) (43 functions inferred and checked, 4 given up on with the pinned reason); on library functions, the modules under [`Curl/Proof/Inferred/`](../lean/projects/Curl/Proof/Inferred.lean) (65 functions of 36 translation units) and [`Libssh2/Proof/Inferred/`](../lean/projects/Libssh2/Proof/Inferred.lean) (15 functions of 9), each the command's output as printed.

**The layers, and the rule that keeps them apart**

```
Machine ─▶ C99 model ─▶ Spec, Contract ─▶ DSL ─▶ a project's Code, Contract.lean, Safety.lean
               │                                          ▲ what a reader reads
               └─▶ C99.Proof ─┬─▶ VCGen    ─┬─▶ a project's Proof/ ▲ what the machine checks
                              └─▶ SepLogic ─┘
```

`Machine` imports no language and no engine. A project's code, contracts and statement, and the surface language itself, never import `C99.Proof`, `VCGen`, `SepLogic` or a project's `Proof/`. `make check` enforces this.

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

1. **Code.** Write each C file as `lean/projects/<Name>/Code/<file>.c.lean` between `c_tu_begin` and `c_tu_end`, with `c_spec_lib C99.Spec` so contracts can say `readable(p, n)`, `writable(p, n)` and so on. Put predicates of your own in `Contract.lean` and name them with `c_spec_pred`. Follow the hostile-input Wide Precondition Template discipline in [SAFETY.md](SAFETY.md#5-public-specification-quality--wide-precondition-templates) (arbitrary pointer offsets, byte-range slice disjointness, no internal-state leaks). List the translation units and contracts in `lean/projects/<Name>.lean`.
2. **Statement.** Write `Safety.lean`: for each contract, a call from `C99.Spec.callState` is `Safe`, `TerminatesSafely`, and meets the postcondition and frame. Choose the `PointerConfig` (matching Pragmatic Systems-C / ISO C2y rules documented in [SAFETY.md](SAFETY.md#4-pragmatic-systems-c--iso-c2y-policy--pre-proof-patching)) and the external functions.
3. **Proof.** Either use `SepLogic` / `SepLogic.PCM` (`WP.adequacy_frame` / `WPTermSep.adequacy_frame`, `AutoSmall`/`AutoStruct`/`AutoWrap`/`AutoLoop`, `derive_c_layout`, `pcm_frame`), or discharge each function's verification condition (`vcFn`) via `VCGen.Call`. See [`Proof/Fill.lean`](../lean/projects/Example/Proof/Fill.lean) and [`SepLogic/PCM/Phase2Tests.lean`](../lean/framework/SepLogic/PCM/Phase2Tests.lean).
4. **Register.** Add a `[[lean_lib]]` and a `[[lean_exe]]` to [`lakefile.toml`](../lakefile.toml), a `Tool.lean` with a `C99.Tool.Project` and a `main`, and the project's name to the two matrices in [ci.yml](../.github/workflows/ci.yml). The Makefile finds the project by its `Tool.lean` and its proof by its `Proof.lean`.
5. **Compare binaries.** For a real upstream, add an `[upstream.<name>]` table to [`lakefile.toml`](../lakefile.toml) (`url`, `commit`, optional `patch`, the covered `files`) and run `scripts/verify.sh binary --project <name>`: each covered file is compiled from the pinned tree and from the printed C, in every group, and the objects are compared (libpsl is the instance). Otherwise keep the reference C in `lean/projects/<Name>/upstream/`, as the example does. A library built by its own recipe (configure, archive) gets one in `scripts/verify.sh`, as zlib has.
6. **Before the proof.** A project without a proof sets `proofRoot := none` and `goal := none` in its audit: `lake exe <name> check-tcb` then audits the code and the statement and fails, saying nothing is proved. `make build` and `make binary-equal` cover it; A project can collect its checked results in `Proof/Partial.lean`. When that file exists, `make check` audits its dependencies and replays it in a fresh Lean kernel. Once `Proof.lean` exists, the same target selects the whole-library gate. The README lists it as translated, not as proved.

From another repository, depend on this one with Lake (`[[require]] name = "oss-proof"`, `git = …`) and import `C99.DSL`, `C99.Spec`, `VCGen`, `C99.Tool`; only the framework is built.

What the framework does not give you yet: a ready-made statement for libraries with state that lives across calls (zlib's invariant-carrying `ContractSafe` is in zlib's own `Safety.lean`), and contract syntax for byte contents (the example states "filled with `v`" as a predicate of its own).

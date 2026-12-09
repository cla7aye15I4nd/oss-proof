# Undefined-Behaviour Standard for `oss-proof`

This file is the normative list of what `oss-proof` treats as undefined behaviour (UB).
The executable functions `Semantics.step` and `Libc.call` implement it, and a `Spec.ContractSafety` theorem means
"no row of this file marked `enforced` or `stricter` is ever violated".
When this file and the Lean code disagree, one of them has a bug; neither wins by default.

## 1. Reference Standard and Platform

| Item | Pin |
|---|---|
| Language standard | ISO C **C2y working draft** (informally "C29"; not yet published). |
| Pinned draft | **N3886** (2026-05-24), the latest working draft listed in the WG14 document log when this file was written. The C2y issue log also cites N3998, which was not verified. Moving the pin is an explicit change to this file. |
| C2y deltas adopted | **N3322** only (zero-length operations on null pointers). Other C2y changes to UB have not been reviewed against the pinned draft; see open item O1. |
| Target | x86-64 Linux, LP64, little-endian, two's complement, IEEE-754 `float`/`double`. |
| Front end | Clang; `lakefile.toml` currently pins `clang-standard = "gnu17"` (open item O2). |

The model has no switches, modes or profiles: `Semantics.step` and `Libc.call` take no policy argument,
and every rule in section 3 is always in force. Where C leaves a choice, this file fixes one behaviour.

Clause numbers below use **C17 numbering** for orientation; C23 and C2y renumber several clauses.

## 2. Status Vocabulary

| Status | Meaning | Covered by the safety theorem |
|---|---|---|
| `enforced` | The model steps to `.ub` exactly where the standard says UB. | Yes |
| `stricter` | The model steps to `.ub` although the standard defines the behaviour. Deliberate; costs completeness only. | Yes |
| `defined` | Implementation-defined or unspecified in C; this file fixes one behaviour for the target. | n/a |
| `relaxed` | The standard says UB, the model accepts it. Deliberate and outside the memory-safety target. | **No** |
| `gap` | The model accepts something this file says is UB, or rejects something C2y defines, unintentionally. Must be fixed. | **No** |

## 3. Rules

"Tests" names files under `tests/sem-diff/`. A dash means no dedicated test exists yet.

### 3.1 Integers

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| INT-1 | Signed overflow in `+`, `-`, `*`, unary `-` | 6.5p5 | `Eval.ofIntExact` | `enforced` | `ub_01`, `ub_09`, `ub_16` |
| INT-2 | Division or remainder by zero | 6.5.5p5 | `Eval.evalIntBinary` | `enforced` | — |
| INT-3 | `INT_MIN / -1` and `INT_MIN % -1` | 6.5.5p6 | `Eval.evalIntBinary` | `enforced` | `ub_02`, `ub_12` |
| INT-4 | Shift count negative or not less than the width of the promoted left operand | 6.5.7p3 | `Eval.evalIntBinary` | `enforced` | `ub_03` |
| INT-5 | Left shift of a negative signed value, or signed result not representable | 6.5.7p4 | `Eval.evalIntBinary` | `enforced` | `ub_03`, `ub_10` |
| INT-6 | Right shift of a negative signed value | 6.5.7p5 | arithmetic shift | `defined` | — |
| INT-7 | Conversion to a signed integer type that cannot represent the value | 6.3.1.3p3 | wraps modulo 2^N (`Eval.ofIntCast`) | `defined` | — |
| INT-8 | Unsigned arithmetic wraps | 6.2.5p9 | wraps | `defined` | — |

### 3.2 Floating Point

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| FLT-1 | Float to integer conversion of NaN, infinity, or a value whose truncation is out of range | 6.3.1.4p1 | `Eval.evalCast` | `enforced` | `ub_05` |
| FLT-2 | Floating division by zero | 6.5.5p5, Annex F | `Eval.evalFloatBinary` | `stricter` | `ub_04` |
| FLT-3 | Other float arithmetic and float-to-float conversion | Annex F | host IEEE-754 via Lean `Float` | `defined` | — |

### 3.3 Pointers and Objects

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| PTR-1 | Dereferencing a null pointer | 6.5.3.2p4 | `load`/`store` need a `.ptr` value | `enforced` | `ub_20` |
| PTR-2 | Load or store outside the bounds of the object | 6.5.6p8 | `Mem.inSubBounds` | `enforced` | `ub_07` |
| PTR-3 | Access through `&s->f` outside member `f` | 6.5.6p8 | `fieldAddr` narrows the pointer to the member | `stricter` | — |
| PTR-4 | Pointer arithmetic leaving `[start, one-past-end]` | 6.5.6p8 | `Eval.evalPtrAddWith` | `enforced` | — |
| PTR-5 | `NULL + 0`, `NULL - 0` yield null; `NULL - NULL` yields 0 | N3322 | `Eval.evalPtrAddWith`, `ptrDiff` | `enforced` | — |
| PTR-6 | `NULL + n` with `n != 0` | 6.5.6p8 | `Eval.evalPtrAddWith` | `enforced` | — |
| PTR-7 | Subtracting pointers into different objects | 6.5.6p9 | `ptrDiff` | `enforced` | — |
| PTR-8 | Subtracting pointers into different members of one object, or a non-multiple of the element size | 6.5.6p9 | `ptrDiff` requires the same subobject | `stricter` | — |
| PTR-9 | `<`, `<=`, `>`, `>=` on pointers into different objects | 6.5.8p5 | `Eval.evalPtrCmpWith` | `enforced` | — |
| PTR-10 | Any use of a pointer to an object whose lifetime ended (heap, block scope, returned frame), including `==` | 6.2.4p2 | block removed; `Eval.evalPtrCmpWith` requires live operands | `enforced` | `ub_08`, `ub_11`, `ub_21` |
| PTR-11 | Access through a misaligned pointer | 6.3.2.3p7 | `Mem.isAligned` at load/store | `enforced` | — |
| PTR-12 | Forming a misaligned pointer without accessing through it | 6.3.2.3p7 | not checked | `relaxed` | — |
| PTR-13 | Store to a `const` object or a string literal | 6.7.3p6, 6.4.5p7 | read-only blocks; `writeTyped` | `enforced` | `ub_14` |
| PTR-14 | Reading an uninitialized automatic object whose address is never taken | 6.3.2.1p2 | unset local has no value | `enforced` | — |
| PTR-15 | Load of uninitialized memory at a scalar type, character types included | 6.2.6.1p5 | `Mem.readTyped` rejects `.undef` | `stricter` | — |
| PTR-16 | Copying uninitialized bytes with `memcpy`/`memmove` | 6.2.6.1 | bytes copied as-is | `defined` | — |
| PTR-17 | Loading a `_Bool` whose stored byte is neither 0 nor 1 | 6.2.6.1p5 | `Mem.readTyped` | `enforced` | — |
| PTR-18 | Integer to pointer conversion other than constant 0 or a syntactic `(T *)(intptr_t)p` round trip | 6.3.2.3p5 | `Eval.evalCast` | `stricter` | — |
| PTR-19 | Pointer to integer conversion into a type narrower than 64 bits, or of a dead pointer | 6.3.2.3p6 | `Eval.evalCastMem` | `enforced` | — |
| PTR-20 | Reading pointer bytes as an integer, or non-zero integer bytes as a pointer | 6.2.6.1 | `Mem.readTyped`, `Mem.decodePtr` | `stricter` | — |
| PTR-21 | Effective-type (strict aliasing) violations | 6.5p7 | memory is untyped bytes | `relaxed` | — |
| PTR-22 | `==` between a one-past-end pointer and a pointer to a different object | 6.5.9p6 | always unequal | `gap` (G4) | — |
| PTR-23 | Loading, storing, passing or returning a struct or union some of whose bytes are uninitialized (padding, or a member never set). The value is the bytes of the object (`Val.agg`), with `.undef` bytes and pointer provenance kept; reading a member that was never set is still PTR-15 | 6.2.6.1p6 | `Mem.readTyped`, `Mem.encodeVal` | `defined` | `35`–`40` |
| PTR-24 | Storing a struct or union value whose byte count is not the size of the type, converting such a value to or from any other type, or using it as an operand or a condition. `c2lean` never produces these: C rejects them at translation time | outside the standard | `Mem.writeTyped`, `Eval.evalCast` | `stricter` | — (litmus `Agg_*`) |
| PTR-25 | Load of a struct or union of size 0 (GNU empty struct) | GNU extension | `Mem.readTyped` needs a non-zero size | `stricter` | — |
| PTR-26 | Modifying an object with temporary lifetime (the struct returned by a call), or using it after the full expression that contains the call | 6.2.4p8 | `c2lean` gives the temporary a stack block that lives until the end of the enclosing block | `gap` (G10) | — |

### 3.4 Functions and Control Flow

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| FN-1 | Call through a null or non-function pointer | 6.5.2.2 | `stepStmt`, `.call` arm | `enforced` | — |
| FN-2 | Call through a function pointer whose type differs from the definition | 6.5.2.2p9 | exact signature match | `stricter` | — |
| FN-3 | Wrong argument count, or an argument that cannot be converted to the parameter type | 6.5.2.2p6 | `Eval.coerceArgs` | `enforced` | — |
| FN-4 | Reaching the `}` of a non-`void` function other than `main` | 6.9.1p12 | `stepStmt`, `.skip` arm, whether or not the value is used | `stricter` | — |
| FN-5 | Call depth exceeding `Mem.maxStackDepth` | outside the standard | `Mem.pushFrame` | `stricter` | — |
| FN-6 | `goto` to a label inside a block that carries its own declarations in `Core.IR` | 6.8.6.1 | `Eval.findLabel` | `stricter` | — |
| FN-7 | Any `va_arg` | 7.16.1.1 | `vaArg` evaluates to nothing | `gap` (G3) | — |

### 3.5 Allocation

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| MEM-1 | `free`/`realloc` of a pointer not returned by the allocator, an interior pointer, or an already freed pointer | 7.22.3.3 | `Mem.freeInDomain`, offset 0 required | `enforced` | `ub_13`, `ub_17`, `ub_18` |
| MEM-2 | Freeing with a different allocator than the one that allocated | 7.22.3.3 | `AllocDomain` check | `enforced` | — |
| MEM-3 | `realloc(p, 0)` with `p != NULL` | C23 7.24.3 | no rule | `enforced` | `ub_15` |
| MEM-4 | Using the old pointer after a successful `realloc` | 7.22.3.5 | old block removed | `enforced` | — |
| MEM-5 | `malloc`/`calloc`/`realloc` may fail and return null at any call | 7.22.3 | `malloc_null`, `calloc_null`, `realloc_oom` | `defined` | — |
| MEM-6 | Memory leak | not UB | not tracked | `gap` (G6) | — |

### 3.6 Library and Environment

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| LIB-1 | `<string.h>` call with a null, dead, out-of-bounds or read-only-for-write buffer, or a string without a terminating NUL | 7.1.4, 7.24.1p2 | `Libc/MemStr.lean` | `enforced` | — |
| LIB-2 | `memcpy` on overlapping ranges | 7.24.2.1 | `Libc.disjointRanges` | `enforced` | `ub_19` |
| LIB-3 | Zero-length `memcpy`, `memcmp` with null pointers is defined | N3322 | `Libc.memcpy`, `Libc.memcmp` | `enforced` | — |
| LIB-4 | Zero-length `memmove`, `memset` (and the other N3322 functions) with null pointers is defined | N3322 | no rule, so UB | `gap` (G2) | — |
| LIB-5 | `snprintf` with an invalid directive, a missing argument, or an argument of the wrong type (e.g. `%s` with a non-string) | 7.21.6.1p9 | arguments unconstrained | `gap` (G1) | — |
| LIB-6 | `%n` in a `snprintf` format | 7.21.6.1 | `Libc.hasPctN` | `stricter` | — |
| LIB-7 | `strftime` with a non-standard conversion, zero size, or a buffer shorter than the size | 7.27.3.5 | `Libc.validStrftimeFmt`, `Libc.strftime` | `enforced` | — |
| LIB-8 | `__builtin_ctz*`/`__builtin_clz*` of zero | GCC/Clang | `Libc.bitscan` | `enforced` | `ub_06` |
| LIB-9 | `close`/`read` on a descriptor that is not open; `open` with `O_CREAT`/`O_TMPFILE` and no mode | POSIX | `Libc/PosixFd.lean` | `stricter` | — |
| LIB-10 | Call to any external function that `lean/Libc/` does not model | — | `Libc.call` yields `.ub` | `stricter` | — |
| LIB-11 | `exit`, `_exit` and `_Exit` end the program with their `int` argument as status; `abort` ends it with status 134 (128 + `SIGABRT`). The state is then `.exited`: final, not UB, and not a return, so no contract postcondition is owed. Any other argument list is UB. `atexit` handlers and stream flushing are not modelled (`atexit` itself is LIB-10), and no logic summary exists for these four | 7.22.4, POSIX | `Libc.call`, `ExtOutcome.exit`, `RunState.exited` | `defined` | `32`, `33` |

## 4. Out of Scope (Assumptions of Every Theorem)

These are not modelled. A theorem says nothing about them.

- **Concurrency**: one thread; no data races (5.1.2.4). The four `__c11_atomic_*` builtins run sequentially.
- **Signals and non-local jumps**: no handler ever runs; `setjmp`/`longjmp` are unmodelled externals (LIB-10).
- **Unsequenced side effects** (6.5p2): `c2lean` fixes one evaluation order; conflicts are not detected (`relaxed`).
- **`restrict`** violations other than LIB-2 (`relaxed`).
- **Stack size in bytes**: only call depth is bounded (FN-5); a single huge frame is not detected.
- **Translation-time UB and constraint violations**: Clang accepted the translation unit.
- **VLAs and `alloca`**: `Core.IR` has no construct for them.
- **Translator and layout**: `c2lean`, Clang's AST and Clang's record layouts are trusted.

## 5. Known Gaps

| ID | Gap | Effect | Fix |
|---|---|---|---|
| G1 | `snprintf` variadic arguments are unconstrained (LIB-5) | **Unsound**: an out-of-bounds read through `%s` is accepted | Parse the format in `Libc.MemStr` and constrain each argument |
| G2 | Zero-length `memmove`/`memset` with null are UB (LIB-4) | Incomplete against C2y | Add the zero-length case as in `Libc.memcpy` |
| G3 | Every `va_arg` is UB (FN-7) | Incomplete: no variadic function body can be verified | Model `va_list` in `Semantics.stepStmt` |
| G4 | One-past-end `==` is always unequal (PTR-22) | **Unsound** corner: in C the result depends on where the two objects are placed, and may be equal | Make that comparison UB or nondeterministic |
| G5 | A bit-field store treats uninitialized neighbouring bits as 0 (`Mem.writeBitfield`) | **Unsound** for PTR-15 on adjacent bit-fields | Keep the storage unit uninitialized, or reject the store |
| G6 | Leaks are not tracked (MEM-6) although `AGENTS.md` lists them as a target | Not covered | Add ownership accounting to `Spec.ContractSafety` |
| G7 | No test compares what a program prints, and no multi-file program is run: `Tests.Run` keeps no output, and `curl` is only translated (section 6) | The tests check the exit status and the UB verdict, nothing else | Model the stdio externals in `Libc/` with the written bytes kept in the state, then compare them with Clang's output and run upstream `curl`'s own test suite |
| G8 | `Libc.call` does not model `printf`, `__builtin_va_start`, `strcpy` and other common externals (section 6), and `Tests.Run` cannot start a `main` with more than two parameters | Incomplete: 198 corpus programs stop at such a call and cannot run on the semantics | Add them to `Libc/` one rule at a time under section 8 |
| G9 | On 95 corpus programs `Semantics.step` reports UB where Clang reports none, at a statement that is neither a call to an unmodelled external nor the end of a non-`void` function (22 loads, 19 assignments, 17 stores, 13 calls of a defined function or of `memcpy`, 9 returns, 8 `if` conditions, 5 global initializers, 2 indirect calls) | Not triaged one by one. Those read so far are integer-to-pointer conversions (PTR-18), accesses past a member (PTR-3) and an empty struct (PTR-25); the rest is either strictness missing from section 3 or a bug in `step` | Triage each one into a row of section 3 or a fix |
| G10 | A temporary of struct or union type is an ordinary stack object of the enclosing block (PTR-26) | **Unsound**: `int *p = f().a; return *p;` runs cleanly here, and Clang's AddressSanitizer reports `stack-use-after-scope`. No corpus program does this. A store into the temporary is accepted too (`ci/0331-modifying-rvalue-temporary-lifetime.undef`), which Clang does not report | End the temporary's lifetime at the end of the full expression, in `c2lean` or with a new `Core.IR` construct |

## 6. How the Model Is Tested

There is one semantics, and the tests run it. `Spec.ContractSafety` is stated about the function
`Semantics.step` with `Libc.call`, and `Tests.Run.runProgram` iterates that same function, so every
test executes the definition the theorems are about. `Tests.Run` adds only the initial state and
one `Oracle` per step. A `main` with parameters starts with `argc = 1` and `argv = {"prog", NULL}`.
[SEMANTICS.md](SEMANTICS.md) describes the layout and what is still missing.

Each program is compiled by Clang twice (`-O0` with ASan and UBSan, and `-O2`), translated by
`c2lean`, and run on `Tests.Run`. The harness compares the exit status and whether UB is reported.
It does not compare output (G7).

| Suite | In the gate | Result on 2026-12-09 |
|---|---|---|
| `Tests.SemanticsLitmus` | `lake test` | 57/57 |
| Local corpus `tests/sem-diff/` (61 programs), where a UB report Clang does not make is a failure | `lake test` | 61/61 |
| Extended corpus (Cerberus, PNVI, TCC, GCC C-Torture; 1587 runnable programs, the local corpus included) | `lake test -- diff` | 1223 agree with Clang, 356 UB reports that Clang does not make, 8 out of fuel |
| Translation of `curl` Profile 0 (235 translation units; translated, not run) | `lake test -- diff` | 235/235 |

On the extended corpus, a value mismatch or a UB that Clang's sanitizers report and the model
misses fails the gate. There are none. The 1223 agreements are 1096 by exit status, 100 UB for
both, 26 UB by a `stricter` row, and `ci/0366-memcpy_zero_size_null.undef`: a zero-length `memcpy`
from a null pointer, which LIB-3 defines and glibc's `nonnull` attribute rejects (O3). The harness
lists that program by name and requires the model to run it cleanly.

The 356 UB reports that Clang does not make do not fail the gate; they measure how much C the
model cannot run yet:

- 198 stop at an external that `Libc.call` does not model (G8): `printf` 79,
  `__builtin_va_start` 46, `strcpy` 8, `sprintf` 8, `__builtin_memcmp` 8, `alloca` and
  `__builtin_alloca` 8, `__builtin_malloc` 4, `__builtin_ffs` 4, `abs` 3, `__builtin_strcmp` 3,
  and 27 more over 21 names.
- 63 reach the `}` of a non-`void` function whose value the caller ignores (FN-4, `stricter`).
- 95 are G9.

Seven programs are excluded by name in `tools/src/diff.rs` (`KNOWN_EXCLUSIONS`), among them
`ci/0201-main-return-type.undef`, a `main` that does not return `int`, whose exit status is not
specified.

The proofs do not use `step` directly. `Logic/Soundness/StepRel.lean` and `LibcRel.lean` state the
same rules as inductive relations and prove that every transition of `step`, and every outcome of
`Libc.call` for the twelve externals that have a logic summary, is a transition of the relation
(`stepRel_of_step`, `call_refines`). Safety of the relation therefore implies safety of the
function (`contractSafety_of_rel`). Those two files are checked by Lean and are not trusted.

The program logic has no abstract value for a struct or union. Its two contract rules
(`contract_of_wp`, `contract_of_wp_globals`) therefore require every parameter type of the contract
to be of another type (`PureEval.hasAbsVal`); a function that takes a struct or union by value can
be run and tested, but not yet verified through the logic.

## 7. Open Items

- **O1** Review the pinned C2y draft's Annex J.2 against section 3 and adopt or reject every delta beyond N3322.
- **O2** Decide whether `c2lean` should translate under `-std=gnu2y` instead of `gnu17`.
- **O3** The local Clang + glibc UBSan build reports a zero-length `memcpy` with a null pointer through the `nonnull` attribute in `<string.h>`, which contradicts LIB-3. The differential harness carries an explicit exception: `N3322_DEFINED` in `tools/src/diff.rs` names the affected corpus programs (today only `ci/0366-memcpy_zero_size_null.undef`), requires the model to run them without UB, and counts them as `n3322=` in the summary line. Still open: a reference build whose `<string.h>` follows N3322, so that the list can be deleted.

## 8. Changing This File

A change to a rule is one commit that updates the row here, the Lean definition it names, and at
least one test that fails before the change and passes after it. A row may be `relaxed` only with a
written reason in section 4, and `gap` only with an entry in section 5.

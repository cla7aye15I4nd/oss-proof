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

"Tests" names files under `tests/`. A dash means no dedicated test exists yet.

### 3.1 Integers

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| INT-1 | Signed overflow in `+`, `-`, `*`, unary `-`, compound assignment (`computeResultType`), and narrow/bit-field `++`/`--` | 6.5p5 | `Eval.ofIntExact`, `c2lean` promotion | `enforced` | `ub_01`, `ub_09`, `ub_16`, `ub_27`, `45` |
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
| FLT-3 | Other float arithmetic, C99 hex float literals, and float-to-float conversion (`long double` mapped to IEEE-754 `f64` on LP64) | Annex F | host IEEE-754 via Lean `Float`; exact hex float parser | `defined` | `45` |

### 3.3 Pointers and Objects

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| PTR-1 | Dereferencing a null pointer | 6.5.3.2p4 | `load`/`store` need a `.ptr` value | `enforced` | `ub_20` |
| PTR-2 | Load or store outside the bounds of the object | 6.5.6p8 | `Mem.inSubBounds` | `enforced` | `ub_07` |
| PTR-3 | Access through `&s->f` outside member `f` (except last-field flexible/trailing `[0]`/`[1]` arrays and union members preserving union size `r.size` bounded by `sub.hi` per 6.7.2.1p16; mid-struct `[0]`, trailing scalar widening, union widening beyond `r.size`, and one-past-end `fieldAddr` are rejected) | 6.5.6p8, 6.7.2.1p16 | `fieldAddr` narrows to member (`Eval.isFlexField`, union `min (sub.hi - newLo) (max r.size fsz)`, `off < sub.hi`) | `stricter` | `42` |
| PTR-4 | Pointer arithmetic leaving `[start, one-past-end]` | 6.5.6p8 | `Eval.evalPtrAddWith` | `enforced` | — |
| PTR-5 | `NULL + 0`, `NULL - 0` yield null; `NULL - NULL` yields 0 | N3322 | `Eval.evalPtrAddWith`, `ptrDiff` | `enforced` | — |
| PTR-6 | `NULL + n` with `n != 0` | 6.5.6p8 | `Eval.evalPtrAddWith` | `enforced` | — |
| PTR-7 | Subtracting pointers into different objects | 6.5.6p9 | `ptrDiff` | `enforced` | — |
| PTR-8 | Subtracting pointers into different members of one object, or a non-multiple of the element size | 6.5.6p9 | `ptrDiff` requires the same subobject | `stricter` | — |
| PTR-9 | `<`, `<=`, `>`, `>=` on pointers into different objects | 6.5.8p5 | `Eval.evalPtrCmpWith` | `enforced` | — |
| PTR-10 | Any use of a pointer to an object whose lifetime ended (heap, block scope, returned frame, or labeled block scope), including `==` and `(T *)(uintptr_t)p` round-trips | 6.2.4p2 | block removed; `Eval.evalPtrCmpWith` and round-trip cast require live operands | `enforced` | `ub_08`, `ub_11`, `ub_21`, `ub_24`, `ub_26` |
| PTR-11 | Access through a misaligned pointer (including `sscanf` outputs) | 6.3.2.3p7 | `Mem.isAligned` at load/store & `Libc.Format` | `enforced` | litmus `P0_5_*` |
| PTR-12 | Forming a misaligned pointer without accessing through it | 6.3.2.3p7 | not checked | `relaxed` | — |
| PTR-13 | Store to a `const` object, `const` local/param, `const` compound literal, `const` struct field, or string literal | 6.7.3p6, 6.4.5p7 | read-only blocks, `Stmt.sealLocal`, `Block.roRanges`, `writeTyped` | `enforced` | `ub_14`, `ub_25` |
| PTR-14 | Reading an uninitialized automatic object whose address is never taken | 6.3.2.1p2 | unset local has no value | `enforced` | — |
| PTR-15 | Load of uninitialized memory at a scalar type, character types and adjacent uninitialized bit-fields included | 6.2.6.1p5 | `Mem.readTyped` rejects `.undef`/`.bits`; `Mem.readBitfield`/`writeBitfield` track per-bit init via `MemByte.bits` | `stricter` | `41`, litmus `G5_*` |
| PTR-16 | Copying uninitialized bytes with `memcpy`/`memmove` | 6.2.6.1 | bytes copied as-is | `defined` | — |
| PTR-17 | Loading a `_Bool` whose stored byte is neither 0 nor 1 | 6.2.6.1p5 | `Mem.readTyped` | `enforced` | — |
| PTR-18 | Integer to pointer conversion other than constant 0 or a syntactic `(T *)(intptr_t)p` round trip | 6.3.2.3p5 | `Eval.evalCast` | `stricter` | — |
| PTR-19 | Pointer to integer conversion into a type narrower than 64 bits, or of a dead pointer | 6.3.2.3p6 | `Eval.evalCastMem` | `enforced` | — |
| PTR-20 | Reading pointer bytes as an integer, or non-zero integer bytes as a pointer | 6.2.6.1 | `Mem.readTyped`, `Mem.decodePtr` | `stricter` | — |
| PTR-21 | Effective-type (strict aliasing) violations | 6.5p7 | memory is untyped bytes | `relaxed` | — |
| PTR-22 | `==`/`!=` between a one-past-end pointer and the start of a different live object | 6.5.9p6 | `Eval.evalPtrCmpWith` compares pairwise-disjoint non-zero oracle-chosen `baseAddr + off` (`Mem.disjointAddr`, `Mem.pickBase`) | `enforced` | litmus `G4_*` |
| PTR-23 | Loading, storing, passing or returning a struct or union some of whose bytes are uninitialized (padding, or a member never set). The value is the bytes of the object (`Val.agg`), with `.undef` bytes and pointer provenance kept; reading a member that was never set is still PTR-15 | 6.2.6.1p6 | `Mem.readTyped`, `Mem.encodeVal` | `defined` | `35`–`40` |
| PTR-24 | Storing a struct or union value whose byte count is not the size of the type, converting such a value to or from any other type, or using it as an operand or a condition. `c2lean` never produces these: C rejects them at translation time | outside the standard | `Mem.writeTyped`, `Eval.evalCast` | `stricter` | — (litmus `Agg_*`) |
| PTR-25 | Load of a struct or union of size 0 (GNU empty struct) | GNU extension | `Mem.readTyped` needs a non-zero size | `stricter` | — |
| PTR-26 | Modifying an object with temporary lifetime (the struct returned by a call), or using it after the full expression that contains the call | 6.2.4p8 | `c2lean` scopes `MaterializeTemporaryExpr` to `ExprWithCleanups` (`Stmt.scope`) and marks materialized temporaries `const` | `enforced` | `41`, `ub_23` |

### 3.4 Functions and Control Flow

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| FN-1 | Call through a null or non-function pointer | 6.5.2.2 | `stepStmt`, `.call` arm | `enforced` | — |
| FN-2 | Call through a function pointer whose type differs from the definition (converting a function pointer to another function-pointer type is defined per 6.3.2.3p8; calling through an incompatible type is UB) | 6.3.2.3p8, 6.5.2.2p9 | `Eval.evalCast` allows fnPtr casts; `stepStmt` enforces exact signature match at calls. A function type takes its parameters unqualified (6.7.6.3p15): `c2lean` drops the top-level qualifiers of parameter types, so `f(const size_t n)` is called through `(*)(size_t)` | `enforced` | litmus `M2_*`, `80_fn_type_ignores_param_qualifiers` |
| FN-3 | Wrong argument count, or an argument that cannot be converted to the parameter type | 6.5.2.2p6 | `Eval.coerceArgs` | `enforced` | — |
| FN-4 | Reaching the `}` of a non-`void` function other than `main` | 6.9.1p12 | `stepStmt`, `.skip` arm, whether or not the value is used | `stricter` | — |
| FN-5 | Call depth exceeding `Mem.maxStackDepth` | outside the standard | `Mem.pushFrame` | `stricter` | — |
| FN-6 | Scoped `goto` across block scopes (preserves enclosing scopes containing target label, unwinds inner scopes freeing locals, allocates uninitialized locals on entry into newly crossed scopes; jumping into a non-existent label is UB) | 6.8.6.1 | `Semantics.resolveGoto`, `Semantics.findLabel` | `enforced` | `46`, `ub_26` |
| FN-7 | C11 variadic `va_start`/`va_arg`/`va_copy`/`va_end` (reading past available arguments, uninitialized/ended `va_list`, or mismatched type is UB) | 7.16.1.1 | `OSState.vaLists`, `stepStmt` `.vaArg`, `Libc.Builtins` | `enforced` | `42`, litmus `G3_*` |
| FN-8 | Reading an object declared without an initialiser after a backward `goto` in the same block has reached its declaration again: the object is indeterminate each time the declaration is reached. Stricter than C in one respect: a pointer to the object taken before the jump dangles after it (in C the object lives on with an indeterminate value) | 6.2.4p6 | `c2lean` (`lower_block_items`): once a label precedes such a declaration in its block, the declaration and the rest of the block are a `Stmt.scope` of their own, which the jump leaves and control re-enters (FN-6); the read is then PTR-14 / PTR-15 | `stricter` | `90`, `ub_29` |

### 3.5 Allocation

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| MEM-1 | `free`/`realloc` of a pointer not returned by the allocator, an interior pointer, or an already freed pointer | 7.22.3.3 | `Mem.freeInDomain`, offset 0 required | `enforced` | `ub_13`, `ub_17`, `ub_18` |
| MEM-2 | Freeing with a different allocator than the one that allocated | 7.22.3.3 | `AllocDomain` check | `enforced` | — |
| MEM-3 | `realloc(p, 0)` with `p != NULL` | C23 7.24.3 | no rule | `enforced` | `ub_15` |
| MEM-4 | Using the old pointer after a successful `realloc` | 7.22.3.5 | old block removed | `enforced` | — |
| MEM-5 | `malloc`/`calloc`/`realloc` may fail and return null at any call | 7.22.3 | `malloc_null`, `calloc_null`, `realloc_oom` | `defined` | — |
| MEM-6 | Live `.libcHeap` / `.customHeap` block leaks at program exit | not UB | `Tests.Run.countLiveHeap` reported in `Tests.Run` & `Tests.IoOracle` (`diff-curl` leak gate) | `defined` | litmus `G6_*` |

### 3.6 Library and Environment

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| LIB-1 | `<string.h>` call with a null, dead, out-of-bounds or read-only-for-write buffer, or a string without a terminating NUL | 7.1.4, 7.24.1p2 | `Libc/MemStr.lean` | `enforced` | — |
| LIB-2 | `memcpy` on overlapping ranges | 7.24.2.1 | `Libc.disjointRanges` | `enforced` | `ub_19` |
| LIB-3 | Zero-length `memcpy`, `memcmp` with null pointers is defined | N3322 | `Libc.memcpy`, `Libc.memcmp` | `enforced` | — |
| LIB-4 | Zero-length `memmove`, `memset` with null pointers is defined | N3322 | `Libc.memmove`, `Libc.memset` | `enforced` | litmus `G2_*` |
| LIB-5 | `snprintf`/`printf`/`fprintf`/`sprintf`/`asprintf` family with an invalid directive, a missing argument, or an argument of the wrong type (e.g. `%s` with a non-string or unterminated buffer); real C11 formatting & 4096-byte glibc `stdout` block buffering | 7.21.6.1p9 | `Libc.Format`, `Libc.Stdio`, `Libc.Common` | `enforced` | `41`, `43`, `ub_22`, litmus `G1_*` |
| LIB-6 | `%n` in a `snprintf` format | 7.21.6.1 | `Libc.hasPctN` | `stricter` | — |
| LIB-7 | `strftime` with a non-standard conversion, zero size, or a buffer shorter than the size | 7.27.3.5 | `Libc.validStrftimeFmt`, `Libc.strftime` | `enforced` | — |
| LIB-8 | `__builtin_ctz*`/`__builtin_clz*` of zero | GCC/Clang | `Libc.bitscan` | `enforced` | `ub_06` |
| LIB-9 | `close`/`read` on a descriptor that is not open; `open` with `O_CREAT`/`O_TMPFILE` and no mode; invalid/unregistered `FILE*`; oracle range & monotonicity invariants (`time`/`gettimeofday`/`clock_gettime` where POSIX mandatory `CLOCK_REALTIME` (`0`) always succeeds on a valid writable LP64 `timespec *` while other clock IDs may fail/`poll`/`select`/`lseek`/`stat`/`accept`/`getaddrinfo`) | POSIX | `Libc/PosixFd.lean`, `Libc/PosixSys.lean`, `Libc/PosixNet.lean`, `Libc/PosixFs.lean`, `Libc/Format.lean` | `stricter` | litmus `P0_5_*` |
| LIB-10 | Call to any external function that `tcb/Libc/` does not model | — | `Libc.call` yields `.ub` | `stricter` | — |
| LIB-11 | `exit` runs registered `atexit` handlers LIFO via `ExtOutcome.callFn` and flushes `stdout` before `.exited`; `quick_exit` runs `at_quick_exit` handlers LIFO without flushing `stdout` (7.22.4.7); `_exit`/`_Exit` end immediately with status without flushing; `abort` ends with status 134 (`128 + SIGABRT`). `.exited` is final, not UB, and not a return. Any other argument list is UB | 7.22.4, POSIX | `Libc.call`, `Libc.PosixSys`, `ExtOutcome.exit`, `ExtOutcome.callFn`, `RunState.exited` | `defined` | `32`, `33`, litmus `ExtOutcome_callFn_*` |

### 3.7 Asynchronous Signals

A signal can arrive before any step (`Oracle.sig`); the theorems quantify over every oracle, so over
every arrival time and every signal number. "Handler context" means: at least one handler is running
(`OSState.sigActive` is not empty). The model is deliberately stricter than ISO C and POSIX here: it has
no `volatile sig_atomic_t` exception and no `errno` exception.

| ID | Behaviour | C17 ref | Model | Status | Tests |
|---|---|---|---|---|---|
| SIG-1 | Delivery. If the oracle delivers signal `n`, a handler is installed for `n` and no handler for `n` is running, the handler is called with the argument `n` before the next statement, as an ordinary call (new frame, call depth FN-5); the interrupted statement runs when the handler returns. With no installed handler, or while the handler for `n` runs, the step is an ordinary step (default dispositions, the blocked mask and pending signals are not modelled). A handler that is not a function of the program with type `void (int)` is UB at delivery | 7.14.1.1, POSIX `sigaction` | `Semantics.deliverSignal`, `Semantics.step`, `StepRel.sig_deliver` | `enforced` | `78`, litmus `SIG_01`–`SIG_03`, `SIG_08` |
| SIG-2 | In handler context, a call to an external function other than `abort`, `_Exit`, `_exit`, `write` (a call to a function of the program is allowed). A pointer argument of such a call must point into storage created since the outermost running handler was entered, or into a read-only object (a string literal, a `const` object) | 7.14.1.1p5, POSIX 2.4.3 | `Semantics.sigCtxOk`, `Semantics.asyncSignalSafe`, `StepRel.sig_ctx_ub` | `stricter` | litmus `SIG_04`, `SIG_05`, `SIG_06` |
| SIG-3 | In handler context, a `load`, `store`, bit-field access or `va_list` operation on an object that existed before the outermost running handler was entered (static, thread, allocated, or automatic storage of an interrupted function, read-only or not). No exception for `volatile sig_atomic_t`, lock-free atomics or `errno` | 7.14.1.1p5 | `Semantics.sigCtxOk`, `StepRel.sig_ctx_ub` | `stricter` | `ub_28`, litmus `SIG_05`, `SIG_06`, `SIG_09` |
| SIG-4 | `signal(n, h)` and `sigaction(n, &act, …)` install `h` for `n`; `SIG_DFL` and `SIG_IGN` remove the entry. `sigaction` installing a handler with `SA_SIGINFO`, `SA_ONSTACK`, `SA_NODEFER` or `SA_RESETHAND` set, with `sa_flags` not initialised, or with an `sa_handler` that is not a pointer value, is UB (these flags change how the handler is entered; the model has one way). No other external changes the handler table and none changes the running handlers: `step` restores both fields after every external call (`sealSig`) | POSIX `sigaction` | `Libc.setSigHandler`, `Libc.sigaction`, `Libc.signalExtRun`, `OSState.sealSig`, `ExtOutcome.sealSig` | `stricter` | `78`, litmus `SIG_07`, `SIG_08` |
| SIG-5 | `alarm(s)` returns an environment-chosen number of seconds (`Oracle.num` clamped to `unsigned`) and arms nothing: the `SIGALRM` it may cause is one of the arrivals of SIG-1. `kill`/`raise` validate their arguments and return; delivery is SIG-1 | POSIX `alarm`, `kill` | `Libc.alarm`, `Libc.kill` | `defined` | `78`, litmus `SIG_08` |

## 4. Out of Scope (Assumptions of Every Theorem)

These are not modelled. A theorem says nothing about them.

- **Concurrency**: one thread; no data races (5.1.2.4). The four `__c11_atomic_*` builtins run sequentially, single-threaded `pthread_mutex_*`/`pthread_rwlock_*`/`pthread_once` run sequentially, and `pthread_create` returns `EAGAIN`.
- **Signals and non-local jumps**: handler delivery is modelled (section 3.7); what follows is not. Delivery happens only between two steps of `Semantics.step`, so one Core-IR statement and one external call are each atomic: a handler never observes a half-finished `memcpy`, and a blocking call is never cut short with `EINTR` by the model itself (the `EINTR` return is an oracle choice, unrelated to delivery). Default dispositions that end the process (`SIGINT`, `SIGTERM`, `SIGSEGV`, …) are not modelled: an unhandled signal is no event. Delivery does not consult the blocked mask (`sigprocmask`, `sa_mask`), so a blocked signal can still be delivered; that only adds behaviours. Leaving a handler other than by returning or ending the process is unmodelled: direct-call `setjmp`/`_setjmp`/`__sigsetjmp` validate the 200-byte x86-64 `jmp_buf` and return `0`, while `longjmp`/`_longjmp`/`siglongjmp` and ucontext (`getcontext`/`setcontext`/`makecontext`) are unmodelled externals (LIB-10). The program logic has no rule for a handler: `Spec.ContractSafety` assumes a start state with no handler installed, and a proof must show that none is ever installed (`signal`/`sigaction` with `SIG_IGN` only). System V shared memory (`shmget`/`shmat`/`shmdt`) is likewise out of scope (LIB-10).
- **Unsequenced side effects** (6.5p2): `c2lean` fixes one evaluation order; conflicts are not detected (`relaxed`).
- **`restrict`** violations other than LIB-2 (`relaxed`).
- **Stack size in bytes**: only call depth is bounded (FN-5); a single huge frame is not detected.
- **Translation-time UB and constraint violations**: Clang accepted the translation unit.
- **VLAs and `alloca`**: `Core.IR` has no construct for them.
- **What `c2lean` rejects** (audit of 2026-12-10). A construct without a faithful lowering is a translation error, never dropped: the attributes `constructor`, `destructor`, `cleanup`, `ifunc`, `weakref`, `overloadable`, `alias` on an object, and every declaration, type or statement attribute that is not on the accepted list below (`assume`, `vector_size`, `naked`, `transparent_union`, …); an object, parameter or local aligned above the alignment of its type (`_Alignas`, `aligned`, or a typedef that carries such an alignment); a cast kind outside the integer, floating, pointer and atomic conversions (the GNU cast to a union); `__builtin_types_compatible_p` outside an integer constant expression and `__alignof__` of an expression (Clang's AST dump does not carry their value); a record tag completed twice with different layouts in one unit (block-scope redeclaration; two unions with the same members count as one); a static initialiser for an anonymous member of a named union, or for a flexible array member (the object would be larger than its type); a call of a `__builtin_` function that has no rule (`__builtin_object_size`, `__builtin_trap`, `__builtin_alloca`, `__builtin_return_address`, …); a variable length array in any position, by making Clang's `-Wvla` an error (the AST dump shows an array parameter `int a[n++]` as `int *a`, so the evaluation of the bound, its side effects and the undefined behaviour of a bound that is not positive would be dropped; `gcc-torture/pr77767` computed a wrong value this way), and the flag `-w`, which would silence that diagnostic; an `offsetof` from a macro expanded more than once at one source position inside an initialiser list (its member cannot be told apart); an integer, floating or character constant, or an enumerator, whose value the AST does not carry; an identifier shaped like a generated name (`__t<N>`, `__sw<N>_…`, `__param_…`, `__knr_…`, `__static_…`, `__wstr_…`, `__glit_…`); a compiler flag that changes the data model or the arithmetic (`-m32`, `-mx32`, `-funsigned-char`, `-fshort-enums`, `-fshort-wchar`, `-fpack-struct`, `-fgnu89-inline`, `-ffast-math` and its parts, `-fms-extensions`, `-mlong-double-*`, a target other than x86-64). After lowering, every function is checked: each label is defined once, each `goto` has its label, and no local is used both as a register and through its address. Unit tests: `test_constructs_without_a_faithful_lowering_are_rejected`, `test_flags_that_change_the_data_model_are_rejected`, `test_variable_length_arrays_are_a_translation_error`. Not covered: an array parameter with a non-constant bound in a function defined in a system header, or under a `#pragma … diagnostic ignored "-Wvla"`, where Clang does not issue the diagnostic; the bound is then not evaluated. In the translated sources that pragma occurs twice: around the `asm` barrier of mbedTLS's `mbedtls_platform_zeroize` (`*(char (*)[len]) buf`, replaced by an empty statement, see below) and around curl's include of the brotli headers, which no configuration here builds.
- **How `c2lean` lowers builtins** (`builtin_rule`; tests `93`, `94`, `96`, `ub_30`): a builtin that `Semantics.step` or `Libc.call` has a rule for keeps its name (`__builtin_memcpy`, `__builtin_bswap32`, `__builtin_ctzl`, `__builtin_va_start`, …); a builtin that is an ISO C library function (`__builtin_strlen`, `__builtin_strcpy`, `__builtin_memcmp`, `__builtin_abort`, `__builtin_printf`, `__builtin_fabs`, …) is a call of that library function; `__builtin_constant_p(e)` does not evaluate `e` and is 1 for an integer constant expression or a literal, 0 otherwise (decided by the translator; the oracle rule of that name in `Libc.call` is no longer reached by translated code); `__builtin_inf()`, `__builtin_huge_val()` and `__builtin_nan("")` are floating constants; `__builtin_assume(c)` evaluates a `c` without side effects and makes a false `c` undefined (it reaches `__builtin_unreachable`, which has no rule), and does not evaluate a `c` with side effects (Clang discards such an assumption, so nothing can be undefined through it); `__builtin_ia32_pause()` is no statement at all.
- **What `c2lean` accepts without modelling** (audit of 2026-12-10; the list is the allow-list in `check_decl_attrs`, `type_attr_is_neutral`, `attributed_stmt_inner`):
  - *no effect on the executions the model defines*: inlining, optimisation, diagnostic and sanitizer attributes (`always_inline`, `noinline`, `cold`, `hot`, `unused`, `used`, `deprecated`, `format`, `warn_unused_result`, `nonstring`, `fallthrough`, loop and branch hints, …), `visibility`, `section`, `weak` (a weak definition is linked like any other and the first definition of a symbol wins; exact while no symbol has both a weak and a strong definition, which holds for curl-core: no symbol with external linkage is defined in two of its 605 units), function `alias` (resolved by the lowering), `may_alias` (the model has no type-based aliasing rule), `register`, an `aligned` attribute or `_Alignas` that does not exceed the type's alignment;
  - *adds undefined behaviour the model does not check, so the model is the more permissive side* ([PLAN.md](PLAN.md) row E10): `_Noreturn` / `noreturn` on a function that returns (6.7.4p8), `nonnull`, `returns_nonnull`, `malloc`, `alloc_size`, `alloc_align`, `assume_aligned`, `const`, `pure`, `counted_by`; `restrict` (also listed above); a struct or union assignment whose operands overlap partially (6.5.16.1p3) is lowered to `memmove` and is defined in the model;
  - *dropped qualifiers*: `volatile` (PLAN row E7) and `_Atomic` on an object, which is then an object of the unqualified type; `_Thread_local` / `__thread` objects are one object per program (exact while there is one thread; part of PLAN row S5);
  - *names*: an assembler label on a declaration (`__asm__("name")`) is ignored and the C name is linked; a non-`static` function or object defined in a header (not in the unit's own file) is not translated and a use of it is a call or access of an undefined symbol, which is UB in the model; a typedef that lowers the alignment (`aligned(1)`) leaves objects and accesses with the alignment of the underlying type, where the model is the stricter side; a pointer to a type with raised alignment is accepted and the raised alignment is not checked on access.
- **Translator, layout, and `long double`**: `c2lean` (`tcb/c2lean/*.rs`, audited in `[check-tcb]` as Compiler TCB), Clang's AST/record layouts (cross-checked via `constAsserts` against `sizeofTy`/`alignofTy`/`fieldLayout?`), and `long double` mapped to LP64 IEEE-754 `f64` are trusted. (2-arg `open` failure `errno` heaplet framing is tracked for P1.)

## 5. Known Gaps

G1–G7 and G10 are now closed (G1 `snprintf` args, G2 N3322 `memmove`/`memset`, G3 `va_list`/`va_arg`, G4 one-past-end `==`, G5 partial bit-fields, G6 heap leak tracking, G7 `stdout` capture & comparison + upstream `curl` CLI test execution on `Semantics.step`, G10 struct temporary lifetime). Remaining gaps:

| ID | Gap | Effect | Fix |
|---|---|---|---|
| G8 | Some obscure C/GNU/POSIX externals (`alloca`, `strtok`, `sin`, etc.) remain unmodelled in `Libc.call` (416 externals are currently modelled) | Incomplete: a subset of corpus programs stop at such a call | Add remaining standard externals to `Libc/` under section 8 |
| G9 | Remaining strict/untriaged UB reports on the extended Cerberus/GCC-torture corpus (161 extra UB reports across 1,617 runnable tests on 2026-12-10, including G8 + FN-4) | Incomplete only; 0 value mismatches and 0 missed UB | Continue triaging remaining corpus cases into section 3 rows or fixes |

## 6. How the Model Is Tested

There is one semantics, and the tests run it. `Spec.ContractSafety` is stated about the function
`Semantics.step` with `Libc.call`, and both `Tests.Run.runProgram` and `Tests.IoOracle.runPreparedIO`
iterate that same function, so every test executes the definition the theorems are about. `Tests.Run`
and `Tests.IoOracle` add only the initial state and one `Oracle` per step (no semantic rules of their own).
[SEMANTICS.md](SEMANTICS.md) describes the layout and what is still missing.

Each single-file corpus program is compiled by Clang twice (`-O0` with ASan and UBSan, and `-O2`),
translated by `c2lean`, and run on `Tests.Run`. The harness compares the exit status, captured `stdout`
(G7), and whether UB is reported. Multi-TU upstream `curl` CLI tests are executed directly via
`oss-proof diff-curl` (`Tests.IoOracle` + `tools/src/os_bridge.rs` Linux syscall proxy) against
upstream `curl/tests/runtests.pl`.

| Suite | In the gate | Result on 2026-12-10 |
|---|---|---|
| `Tests.SemanticsLitmus` and the two linker litmus cases of `cproof test-sem` | `lake test` | 80/80 |
| Local corpus `tests/` (99 programs), where any disagreement or extra UB fails, and so does a program the translator rejects | `lake test` | 99/99 (exit status + `stdout` + UB) |
| Extended corpus (Cerberus, PNVI, TCC, GCC C-Torture; 1,617 runnable programs, local included) | `lake test -- diff` & CI `verify` | 1,447 agree with Clang (1,311 value+`stdout`, 106 UB, 29 stricter, 1 N3322), 0 mismatches, 0 missed UB, 161 extra UB, 9 out of fuel (Lean eval: 28.7 s). 55 programs are not translated (33 before the audit of 2026-12-10). The audit rejects 9: 7 with an over-aligned object, 1 GNU cast to a union and 1 block-scope redefinition of a record tag; 6 of them agreed with Clang before, 3 were extra UB. The builtin, flexible-array and variable-length-array rules reject 13 more: 9 call a builtin without a rule (`__builtin_alloca` 3, `__builtin_ffs` 4, `__builtin_longjmp` 1, `__builtin_trap` 1), 3 initialise a flexible array member statically, 1 has an array parameter with the bound `a++` (`pr77767`); 2 of the 13 agreed with Clang before, 11 were extra UB. 23 other programs went from extra UB to agreement (most called `__builtin_abort` or another library builtin, which had no rule under that name) |
| `curl`'s own test suite (`runtests.pl` on `Semantics.step` + `Libc.call` via `oss-proof diff-curl`) on curl-core, the pinned reference image | CI `curl-core-build` (`1..19`) & 8-shard `curl-core-diff` matrix | 893 tests pass on the whole suite, locally and in CI (2026-12-10); the 16 others are listed by cause in [PLAN.md](PLAN.md) Phase 4 and excluded |
| The same on `curl-full` (upstream head, glibc headers, every protocol) | CI `verify` (`1..20`) & 16-shard `curl-cli-diff` matrix | 236 TUs linked with the glibc bridge `Musl.Glibc` and `Musl.All` |

On the extended corpus, a value mismatch, `stdout` mismatch, or a UB that Clang's sanitizers report
and the model misses fails the gate. There are none. The 161 extra UB reports do not fail the gate;
they combine unmodelled externals (G8), non-`void` fall-through (FN-4, `stricter`), and remaining G9
strictness items.

Six programs are excluded by name in `tools/src/diff.rs` (`KNOWN_EXCLUSIONS`), among them
`ci/0201-main-return-type.undef`, a `main` that does not return `int`, whose exit status is not
specified.

The proofs do not use `step` directly. `Logic/Soundness/StepRel.lean` and `LibcRel.lean` state the
same rules as inductive relations and prove that every transition of `step`, and every outcome of
`Libc.call` for the twelve externals that have a logic summary, is a transition of the relation
(`stepRel_of_step`, `call_refines`). `StepRel` is the statement rules (`StmtRel`) plus the two signal
rules of section 3.7; from a state with no handler installed and none running the signal rules
cannot fire (`stmtRel_of_stepRel`), and the logic keeps every state it reaches in that form.
Safety of the relation therefore implies safety of the function (`contractSafety_of_rel`). Those two
files are checked by Lean and are not trusted.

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

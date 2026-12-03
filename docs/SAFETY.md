# What is proved and what is trusted

## 1. What is proved

[`Zlib.Proof.LibzAsm.libz_safety`](../lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) proves [`Zlib.Spec.Goal.libz_safety`](../lean/projects/Zlib/Safety.lean) with no hypotheses. It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The statement is about patched zlib (`1.4.0.1-motley`: commit `617e19a8` plus [`patches/zlib.patch`](../patches/zlib.patch); the commit is pinned in [`lakefile.toml`](../lakefile.toml), `[upstream.zlib]`), built as the default static library for x86-64 Linux (LP64).

It has this shape. There is an invariant `Inv` over the client's view of open streams and files, the set of library-owned heap blocks, the memory and the OS state, such that:

- `Inv` holds after library initialisation, with no stream open and nothing allocated.
- `Inv` survives anything a well-behaved client does between calls (`ClientFrame`): changing its own buffers, allocating and freeing its own memory, changing the read budget, interleaving calls on several streams and `gzFile`s. The client may not touch library-owned blocks, read-only globals, `errno`, the `strerror` buffer, or a stream's internal pointers (`state`, `zalloc`, `zfree`, `opaque`).
- For each of the 86 documented `zlib.h` functions, the theorem covers calls satisfying the invariant, the source contract and the caller obligations, including those on user callbacks. [Contract collection](../lean/projects/Zlib.lean) · [Call obligations](../lean/projects/Zlib/Safety.lean)

  1. With any OS read budget, **every execution avoids undefined behaviour**. No finite sequence of modeled steps reaches `RunState.ub` (`C99.Sem.Safe`).
  2. If the initial OS read budget is finite, **at least one execution returns**. The predicate `C99.Sem.TerminatesSafely` adds this return witness to `Safe`. Other nondeterministic executions may diverge under this definition. [Semantic definitions](../lean/framework/C99/Semantics.lean#L1002)
  3. With any budget, **every return** satisfies the contract's `ensures` and re-establishes `Inv`. Existing blocks outside the call's permitted writes are unchanged. The new ownership set tracks every newly allocated heap block still live on return and is empty when the client view is empty. [`ContractCallSafe`](../lean/projects/Zlib/Safety.lean#L118)

One checked `example` per contract is in [`lean/projects/Zlib/Proof/Libz/`](../lean/projects/Zlib/Proof/Libz/FinalLedger.lean).

**Not claimed.** Functional correctness of the compressed or decompressed data. Custom allocators (only `zalloc == NULL`, `zfree == NULL`). Concurrent use. The 9 undocumented exports (`deflateResetKeep`, `get_crc_table`, `gzvprintf`, `inflateCodesUsed`, `inflateResetKeep`, `inflateSyncPoint`, `inflateUndermine`, `inflateValidate`, `zError`) are translated and compiled (95 exports in total) but have no public contract of their own.

## 2. What is trusted

Run `lake exe zlib check-tcb` to print the current line counts and limits for the model, shared vocabulary and zlib statement. The framework defines the audited files and shared budgets. Each project names its statement files and budget in its tool. [Framework audit](../lean/framework/C99/Tool.lean) · [zlib audit configuration](../lean/projects/Zlib/Tool.lean)

| Trusted component | Scope and checks |
| --- | --- |
| Machine and C language model | The audit counts the shared machine model, C syntax, operational semantics, thread semantics and C printer. It checks the trusted framework files for forbidden project identifiers. [Machine](../lean/framework/Machine.lean) · [C99](../lean/framework/C99.lean) |
| Shared contract vocabulary | Contracts use shared predicates for readable and writable memory, frame preservation, leaks and function entry. [Contract record](../lean/framework/C99/Contract.lean) · [Predicates](../lean/framework/C99/Spec.lean) |
| zlib's statement | The project defines the client view of streams and `gzFile`s and the safety property for every public contract. `make check P=Zlib` also checks public API coverage. [zlib contract vocabulary](../lean/projects/Zlib/Contract.lean) · [Safety goal](../lean/projects/Zlib/Safety.lean) |
| Lean kernel | `make check` replays the proof in a fresh kernel. `make check-external` runs con-leche, an independent checker with a machine-checked consistency proof. Its `.olean` parser and the Lean compiler and runtime remain trusted. [con-leche](https://github.com/leanprover/con-leche) |
| Correspondence with the pinned C sources | `make binary-equal P=Zlib` compares all 15 object files and `libz.a` byte for byte. It compiles layout assertions against the translated and reference ABI declarations. [Fidelity check](../scripts/verify.sh) · [ABI assertions](../lean/projects/Zlib/Tool.lean) |
| C compiler, libc and kernel | Applying the theorem to the executable assumes the compiler implements the modeled C operations and that libc and the kernel satisfy the external call rules. [Machine libc model](../lean/framework/Machine/Libc.lean) |

`make check` also enforces: no `sorry` and no `axiom` in any source file, and no axiom other than the three standard ones reachable from any declaration of the proof.

## 3. Manual Undefined-Behavior Exceptions

`zlibPointerConfig` in [`lean/projects/Zlib/Safety.lean`](../lean/projects/Zlib/Safety.lean#L16-L17) enables three permissive `PointerConfig` flags in [`lean/framework/C99/Semantics.lean`](../lean/framework/C99/Semantics.lean#L16-L20). Any safety theorem proven under `zlibPointerConfig` relies on Clang preserving these runtime behaviors at the cited call sites:

| Flag / Rule | Runtime Semantics & Guard | Patched zlib & Lean Call Sites | Effect on Safety Claim |
| --- | --- | --- | --- |
| `allowAddZeroAny = true` | In [`evalPtrAdd`](../lean/framework/C99/Semantics.lean#L126-L136), when `idx == 0` and `p` is `.null` or any `.ptr b off`, pointer addition returns `some p` without checking block liveness (`m.blocks b`) or offset bounds (`0 ≤ off ≤ blk.size`). In [`stepExprPure`](../lean/framework/C99/Semantics.lean#L505-L525) (`.assignRhsF`), when `op ∈ {.addEq, .subEq}` on a writable, in-bounds, aligned, non-const pointer lvalue with RHS integer `0` and `readVal = none`, the compound assignment is a no-op returning `.undef` without modifying `m`. | `gzseek64` (`build/reference/gzlib.c:435`, [`lean/projects/Zlib/Code/gzlib.c.lean`](../lean/projects/Zlib/Code/gzlib.c.lean#L304)) and `gz_skip_have` (`build/reference/gzread.c:315`, [`lean/projects/Zlib/Code/gzread.c.lean`](../lean/projects/Zlib/Code/gzread.c.lean#L248)) execute `state->x.next += n;` when `n == 0` and `x.next` is `NULL`, uninitialized (`malloc`), or refers to a previously expired caller buffer. `inflateSync` (`build/reference/inflate.c:1302`, [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L1023)) executes `strm->next_in += len;` with `len == 0` when the caller passes `avail_in == 0`, which the contract allows with `next_in` `NULL` or stale. | Excludes `RunState.ub` on zero-offset pointer arithmetic in `gz*` read/seek paths; any compiler-introduced trap/poison on `NULL + 0`, uninitialized `p += 0`, or dangling `p + 0` sits outside the Lean guarantee. |
| `allowNullDiffNull = true` | In [`evalPtrDiff`](../lean/framework/C99/Semantics.lean#L138-L150), `NULL - NULL` matches `.null, .null` and returns `some (.int .i64 0)` (matching C++, whereas C17/C23 leave `NULL - NULL` undefined); non-null distinct-block or out-of-bounds subtraction still steps to `ub`. | `compress2_z` (`build/reference/compress.c:63`, [`lean/projects/Zlib/Code/compress.c.lean`](../lean/projects/Zlib/Code/compress.c.lean#L63)) evaluates `stream.next_out - dest` at exit when caller passes `dest == NULL` and `*destLen == 0`. | Excludes `RunState.ub` for zero-capacity `compress*` calls with `dest == NULL`; assumes target compiler evaluates `NULL - NULL` to `0`. |
| `allowUndefUIntRead = true` | In [`undefUIntDeref?`](../lean/framework/C99/Semantics.lean#L629-L639) and [`Step.readUndefInt`](../lean/framework/C99/Semantics.lean#L649-L653), dereferencing an aligned, in-bounds, non-conflicting pointer to an unsigned integer type (`!k.signed`) whose bytes contain only `.byte _` or `.undef` (never `.ptrFrag`/`.fnFrag`) nondeterministically yields every possible `v : BitVec k.bits`. | `slide_hash` (`build/reference/deflate.c`, [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L69)) loops `m = *--p; *p = (Pos)(m >= wsize ? m - wsize : NIL);` across all `wsize` `u16` entries of `s->prev` allocated via `zcalloc` → `malloc` (`lean/projects/Zlib/Code/zutil.c.lean#L77`), including entries never yet written by `INSERT_STRING`. | Excludes `RunState.ub` on reading indeterminate `unsigned short` heap bytes in `slide_hash` while remaining sound against every concrete 16-bit value (`∀ v : BitVec 16`); assumes Clang does not treat uninitialized `Pos` reads in `slide_hash` as LLVM `poison` reaching UB. |

**The flags are global, the list of sites is not proved complete.** The theorem is stated under `zlibPointerConfig`, so the permissive rules are available at every pointer operation of the library, not only at the sites above. The table lists the sites known to need them; nothing in the proof singles them out. The complete list would be obtained by guarding these sites in the C source and re-checking the whole proof with the flags off: every proof that then fails is a site.

- **Array members within an allocation.** On array-to-pointer conversion, `Sem.readPlace` retains the block ID and byte offset and drops the declared array length. `Sem.evalPtrAdd` permits a result anywhere from the start through one past the end of the enclosing block. `Sem.evalPtrDiff` checks the common block, offset bounds and element stride but has no record of a common array. Scalar reads and writes check the block, width and alignment. A pointer one past an array member can therefore designate an initialized sibling in the model. This also applies with all permissive pointer flags disabled. In patched zlib, `deflate.h:210` declares `bl_count[MAX_BITS+1]` inside the deflate state and `trees.c:555` indexes it for `0 ≤ bits ≤ MAX_BITS`. The upper bound follows from that loop; block safety alone does not establish it. [Pointer arithmetic and array decay](../lean/framework/C99/Semantics.lean) · [Block access checks](../lean/framework/Machine/Mem.lean) · [Member declaration](../lean/projects/Zlib/Code/abi.h.lean#L381) · [Loop guard](../lean/projects/Zlib/Code/trees.c.lean#L201).

### Additional Source-Level Modeling Boundaries

- **Implementation-defined signed right-shift (`>>`)**: Following C99/C17 §6.5.7/5 on x86-64 LP64 Clang, [`evalIntBinary`](../lean/framework/C99/Semantics.lean#L172-L185) models signed right-shift `>>` on negative operands as two's-complement arithmetic right-shift (`BitVec.sshiftRight`) while retaining UB (`0 ≤ i1`) for signed left-shift `<<` (exercised by `state->flags >> 9` at [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L498) and `value >>= put` at [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L533)).
- **Strict aliasing / word-braid checksums**: [`Machine.Mem`](../lean/framework/Machine/Mem.lean) models memory as untyped byte arrays without C effective-type tags. In [`crc32_z`](../lean/projects/Zlib/Code/crc32.c.lean#L169-L249), aligned word-sized pointer casts (`(z_word_t const *)buf`) assume target compliance under Clang's LP64 ABI / `-fno-strict-aliasing` or compiler code generation verified via `make binary-equal`.
- **Variadic arguments (`gzprintf`)**: [`Libc.ExtOk`](../lean/framework/Machine/Libc.lean#L93-L113) requires a NUL-terminated format string without `%n` (`SafeFmtString`) for `snprintf`/`vsnprintf`, without type-checking C variadic argument conversions at runtime; callers of [`gzprintf`](../lean/projects/Zlib/Code/gzwrite.c.lean#L421-L426) must supply format-matching variadic arguments.
- **`deflatePrime` unbuffered-symbol precondition (`zlib.h:825–829`)**: Per `zlib.h`, [`deflatePrime`](../lean/projects/Zlib/Code/deflate.c.lean#L503-L506) may only be called right after `deflateInit*`/`deflateReset*` or after `deflate(..., Z_BLOCK)` when no symbols remain buffered in `sym_buf` (`strm->state->sym_next == 0`), preventing `pending_buf` bit insertion from overwriting `sym_buf` (`pending_buf + lit_bufsize`).


## libpsl formal safety goals

The pinned `-Druntime=no` build has a whole-library memory-safety theorem,
`Libpsl.Proof.libpsl_safety`. Its public statement, `Libpsl.Spec.Goal.libpsl_safety`, combines sequential safety and concurrent reader
safety. [Public statement](../lean/projects/Libpsl/Safety.lean) · [Proof](../lean/projects/Libpsl/Proof.lean)

The sequential statement covers `LookupStringInFixedSet` and `GetUtfMode` in the independently
initialized lookup unit, and all 22 public `src/psl.c` APIs across finite call and client-memory
histories in the linked program. The concurrent statement uses the same linked program. Both
statements use strict pointer rules. The linked program assumes its external handler satisfies
`Libpsl.External.RuntimeContracts`. [Sequential statement](../lean/projects/Libpsl/SequentialSafety.lean) · [Concurrent statement](../lean/projects/Libpsl/ConcurrentSafety.lean)

The concurrent goal ranges over every nonempty finite `ThreadPool` cohort, with each reader using
one of the three counter or five domain-query source contracts. Every thread starts in its actual
`callState`; the selected contract's precondition and typed arguments hold in the common entry
memory. Caller buffers and the live context remain protected, and each thread has writable errno
and optional strerror storage disjoint from other TLS cells and protected blocks. The shared handle
is either the initialized `builtin_psl` global or a context returned by an actual loader call whose
source postcondition established it and whose validity continues through a sequential API history.
Every finite scheduler trace must avoid `ub`, preserve the designated source blocks, and establish
the source postcondition for each returned reader. The scheduler may leave readers unfinished.
Once every reader has returned, a separate `psl_free` call has at least one execution that returns.
[Concurrent safety goal](../lean/projects/Libpsl/ConcurrentSafety.lean)

The sequential `src/psl.c` goal requires safety on every execution and the postcondition and frame
on each return. Whether a call returns remains open in that goal. For the two lookup-unit contracts,
the goal also requires a finite execution reaching a return from each admissible call state.
[Sequential safety goals](../lean/projects/Libpsl/SequentialSafety.lean)

The scheduler relation in this guarantee is `C99.Sem.ThreadPool.Step`. The scope of its
memory-access guarantees is described in [section 4.C](#c-open-model-discrepancies).

The API-history model gives callers block authority through pointer arguments, writable buffers,
raw writes, frees, stack release, errno, and opaque stdio handles. It excludes the initialized block
IDs of the four file-static writable scalar objects `_psl_file_time`, `_psl_nsuffixes`,
`_psl_nexceptions`, and `_psl_nwildcards` from that authority. Their declaration names, static
linkage, integer-like types, and initialized global blocks are derived from `allFiles`; the source
AST scan establishes that their addresses are not taken. The counters and file time remain mutable
source globals and are read by value. Actual API calls still use their source contracts and
preconditions, and their proved call frames preserve these blocks across sequential histories.
This is an explicit client-ownership boundary in the formal history model; it is not a claim that
arbitrary integer-to-pointer fabrication is impossible in the C ABI. A reader TLS cell or stdio
handle cannot designate one of these private blocks in the model.

## libpsl external contracts

The pinned `-Druntime=no` x86-64 Linux static archive contains 62 translated library functions
and exposes 22 public entry points. The source declarations carry the public contracts.
[API declarations](../lean/projects/Libpsl/Code/src/psl.c.lean) · [Public contract inventory](../lean/projects/Libpsl.lean)

The fidelity gate compiles the same emitted Lean C units and ABI `_Static_assert`s with pinned
Clang 18 and CompCert, and compares the resulting archive bytes against the pinned patched
upstream build. The symbol boundary differs slightly between compilers: Clang's glibc headers
inline `atoi` through `strtol`, while CompCert retains the `atoi` call. The two CompCert-visible
lookup-unit internal functions are also represented in its archive symbol view. `stat64` and
`fopen64` are the platform aliases used by this x86-64 glibc build. The external contract below
therefore treats `atoi`/`strtol` as the same decimal conversion boundary, with glibc's defined
wrapping behavior on overflow as an assumption of the validated platform.

The binary check uses the system glibc headers and compares the archive's symbol set with the
installed header and the 20 glibc/POSIX imports below. The allocator contracts preserve the
thread's errno cell identity and read budget. A failed allocation may write `ENOMEM` to that cell.
[Archive check](../scripts/verify.sh) · [Runtime contracts](../lean/projects/Libpsl/External/Runtime.lean)

| Functions | Assumptions at the C boundary |
| --- | --- |
| `malloc`, `calloc`, `realloc`, `free` | Successful allocations provide fresh writable storage. `calloc` checks the product and zeroes its result. For a positive size, failed `realloc` preserves the old allocation and successful resizing preserves the common prefix. The glibc zero-size case on a live allocation releases it. `free` accepts null or a live allocation owned by the caller. |
| `memchr`, `memcpy`, `strchr`, `strcmp`, `strcpy`, `strlen`, `strncmp`, `strstr` | Reads respect the byte bound or the terminating nul as applicable. Search results point into the original input or are null. Copies require sufficient writable destination storage and the overlap conditions of the corresponding function. |
| `atoi` / `strtol` | Converts a terminated string as decimal. Clang's glibc headers implement the configured inline `atoi` via `strtol` with base ten and a null end pointer; CompCert leaves an `atoi` import. The external contract assumes the configured glibc conversion returns an integer even when the decimal value is outside the range of `int`. The memory-safety claim does not depend on which integer it returns. |
| `qsort` | Permutes the specified array within its allocated extent and calls the translated comparator on valid elements. |
| `fopen64`, `fclose`, `feof`, `fgets`, `fread` | Model valid stream lifetimes, open failures, EOF, short reads and errors. Writes stay within the supplied destination and obey the returned length or the successful line termination guarantee. |
| `stat64` | Reads a terminated pathname and writes the x86-64 glibc status structure on success. The caller uses its modification time only after success. |

The translation uses x86-64 System V integer bit-field layout. Reads and masked writes require
initialized bytes throughout the field's storage range. The loader sets its one-bit `utf8` flag
in a context allocated by `calloc`. The ELF check resolves calls between the two archive members
before comparing the external symbol set.

---

## 4. Pragmatic Systems-C / ISO C2y Policy & Pre-Proof Patching

For moving roadmap libraries, `oss-proof` targets **Pragmatic Systems-C / ISO C2y (WG14 N3322)** LP64 semantics rather than pedantic strict C17. The boundary between what gets patched upstream (`patches/<lib>.patch`) and what is modeled directly in LP64 operational semantics is explicit:

### A. Genuine Defects — Patched in `patches/<lib>.patch` Before Proving

Scanned automatically before proving via [`oss-proof ub-audit`](../tools/src/ub_audit/mod.rs) (plus Clang ASan/UBSan/function-type checks):

| Cat. | Defect Class | Examples |
| --- | --- | --- |
| **A** | Signed integer overflow corrupting offsets, lengths, or sizes | `gzseek64` (`GZ_OFF_MAX - pos` for `pos < 0`), `vector_add` (`v->max *= 2`), `psl_load_fp` counter `++` |
| **B** | Real out-of-bounds or one-before-start pointer arithmetic | `psl.c` backward loop forming `domain - 1`, `graph + length` (`length > 0`) before `NULL` check |
| **C** | Allocator size overflow / wraparound (`sz *= 2`, `n * sizeof(T)`) | `realloc(psl->dafsa, size *= 2)` without `SIZE_MAX / 2` guard |
| **D** | Incompatible function-pointer call UB (`C99 §6.3.2.3/8`) | Casting typed comparator pointers directly to `qsort`'s `const void *` comparator |
| **E** | Hostile-input bounds or postcondition bugs | Missing loop index guards (`is_ip6`), `offset == -1` instead of `< 0` |
| **F** | Error-path heap or handle leaks (`NoHeapLeak`) | Failure exits leaking an initialized handle or buffer |

### B. Behavior covered by the current model

- The pointer configuration selects the rules for zero-offset pointer arithmetic and `NULL - NULL`. zlib enables the three exceptions in section 3. libpsl uses `strictPointerConfig` with all three disabled. [Pointer semantics](../lean/framework/C99/Semantics.lean) · [libpsl configuration](../lean/projects/Libpsl/SequentialSafety.lean)
- The model uses untyped bytes and an arithmetic right shift for signed negative operands. Under `allowUndefUIntRead`, the guarded unsigned read in section 3 can return any value of its width. [Memory](../lean/framework/Machine/Mem.lean) · [Expression semantics](../lean/framework/C99/Semantics.lean)

### C. Open model discrepancies

**Subobject bounds in ordinary expressions.** On the audited LP64 layout, `p.a + 1` and `&p.tail` have the same block and byte offset. C permits forming the first pointer but dereferencing it has undefined behavior. Reading through `int *q = p.a; q[i]` with `i == 1` succeeds under the model’s allocation checks and yields `42`. The direct subscript below retains enough type information for Clang to diagnose the C error. Compiling with `clang -O1 -fsanitize=array-bounds -fno-sanitize-recover=array-bounds` and running the program reports an out-of-bounds index for `int[1]`.

```c
struct Pair { int a[1]; int tail; };
int main(void) {
    struct Pair p = {{1}, 42};
    volatile int i = 1;
    return p.a[i];
}
```

Array initializers for fixed-size members check the declared length. For `char value[1] = "x"`, only the byte for `x` fits. The zlib Clang binary comparison rejects diagnosed array subscripts and pointer arithmetic outside a known array. Subscripts through pointers reloaded from memory still lack an originating array bound. Full enforcement requires retaining the originating array extent through decay, pointer arithmetic, pointer storage and reload, and distinguishing a one-past pointer from a dereferenceable element in the execution and proof rules. [Binary comparison](../scripts/verify.sh) · [Stored pointer fragments](../lean/framework/Machine/Mem.lean) · [Index evaluation](../lean/framework/C99/Semantics.lean).

- **Zero-length libc calls.** The patch policy leaves N3322 zero-length buffer idioms in upstream sources. The public predicates `OptReadable` and `OptWritable` admit `NULL` at length zero. In the shared libc model, `memcpy`, `memmove`, `memset` and `memcmp` require every buffer argument to be a pointer into a live block even at length zero. The empty range can start one past the last byte, and a destination still requires write permission. For example, `Machine.Libc.ExtStep` assigns `.ub` to `memcpy(NULL, NULL, 0)`. Supporting that call in the model remains open. [Contract predicates](../lean/framework/C99/Spec.lean) · [Libc call rules](../lean/framework/Machine/Libc.lean) · [Memory bounds](../lean/framework/Machine/Mem.lean)
- **Concurrent readers.** `ThreadPool.DRFSafe` requires every reachable pool to avoid undefined behaviour and conflicts between step footprints. The external handler interface gives no bound on the bytes a call can read or write or the blocks it can free. A dispatched external call therefore covers all bytes and blocks. For example, a failing libpsl allocator can write the caller's errno cell. This approximation can flag independent calls as races. Proving data-race freedom for libpsl requires showing that its readers' accesses meet the fractional-ownership rules. [Thread semantics](../lean/framework/C99/Threads.lean) · [Allocator example](../lean/projects/Libpsl/Proof/Concurrency/PoolSim.lean) · [Ownership theorem](../lean/framework/SepLogic/PCM/DRF.lean)
- **Further language support.** Exposed-block provenance for pointer/integer conversions and bit-field updates on partially uninitialized storage remain framework extensions. [Framework roadmap](ROADMAP.md#2-framework-features)

---

## 5. Public Specification Quality & Wide Precondition Templates

The Lean kernel guarantees that every proof satisfies its stated contract, not that the stated contract is wide enough for real C callers or covers every exported ELF symbol. To prevent overly narrow, implementation-leaking, or vacuous public specifications:

1. **Standard Wide Precondition Templates (Hostile-Input Default):** Public contracts for new libraries should be built from composable byte-granular templates over [`SepLogic.PCM`](../lean/framework/SepLogic/PCM.lean) (allowing arbitrary pointer offsets, embedded structs, disjoint slices within one allocation, `NULL` with `len = 0`, and universally quantified `∀` scalar integers): `PureScalar`, `ReadBuf(p, n)`, `WriteBuf(p, n)`, `InOutBuf(p, n)`, `CStr(p)`/`OptCStr(p)`, `OutCell(p, T)`/`OptOutCell(p, T)`, and `(block, offset)`-keyed `HandleInit`/`HandleOp`/`HandleFree`.
2. **Spec-Smell Markers (`M1`–`M8`) Flagged for Review:**
   - **M1 (`INTERNAL_STATE_LEAK`):** Public `requires` dereferencing opaque internal fields (`strm->state->status`, `st->gzindex`, `st->sym_next`).
   - **M2 (`MAGIC_CONST_IN_PRE`):** Hardcoded internal state codes or undocumented numeric limits inside public `requires`.
   - **M3 (`WHOLE_BLOCK_OR_ZERO_OFFSET`):** Whole-block `PtrDisjoint`/`block(a) != block(b)` or hardcoded offset-0 (`.ptr b 0`) where byte-range `SeparatedSlices` / `PointsToRaw` applies (rejects embedded structs and sub-slices).
   - **M4 (`MISSING_NULL_WHEN_ZERO_LEN`):** Requiring non-null pointers when `len = 0` or on arguments explicitly null-checked by the C body.
   - **M5 (`HIGH_PRECOND_COMPLEXITY`):** Public `requires` with `≥ 5` boolean connectives, nested `==>` implications, or `≥ 5` lines (clean APIs empirically sit at 0–3 connectives and 0 implications).
   - **M6 (`SCALAR_DOMAIN_RESTRICTION`):** Restricting plain integer inputs without an explicit upstream header citation (instead of proving safe error return on out-of-range inputs).
   - **M7 (`UNAUDITED_EXTRA_PRECOND`):** Custom precondition predicates outside the standard template vocabulary lacking an explicit header-documentation citation.
   - **M8 (`WEAK_PTR_POSTCOND`):** Pointer-returning public APIs whose postcondition only proves type well-formedness (`RetCanon`) instead of a usable caller guarantee (`CStr`, `HandleValid`, or `PointsToRaw`).
3. **Export Accounting:** Every global exported ELF symbol in a library's static archive should either carry a verified public contract or appear in an explicit audited exclusion manifest with rationale (such as zlib's 9 undocumented exports listed in Section 1).

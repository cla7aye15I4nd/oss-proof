# What is proved and what is trusted

## 1. What is proved

[`Zlib.Proof.LibzAsm.libz_safety`](../lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) proves [`Zlib.Spec.Goal.libz_safety`](../lean/projects/Zlib/Safety.lean#L156) with no hypotheses. It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The statement is about patched zlib (`1.4.0.1-motley`: commit `617e19a8` plus [`patches/zlib.patch`](../patches/zlib.patch); the commit is pinned in [`lakefile.toml`](../lakefile.toml), `[upstream.zlib]`), built as the default static library for x86-64 Linux (LP64).

It has this shape. There is an invariant `Inv` over the client's view of open streams and files, the set of library-owned heap blocks, the memory and the OS state, such that:

- `Inv` holds after library initialisation, with no stream open and nothing allocated.
- `Inv` survives anything a well-behaved client does between calls (`ClientFrame`): changing its own buffers, allocating and freeing its own memory, changing the read budget, interleaving calls on several streams and `gzFile`s. The client may not touch library-owned blocks, read-only globals, `errno`, the `strerror` buffer, or a stream's internal pointers (`state`, `zalloc`, `zfree`, `opaque`).
- For each of the 86 contracts in [`Zlib.allContracts`](../lean/projects/Zlib.lean#L47) (one per documented `zlib.h` function; each is written on the function itself in `lean/projects/Zlib/Code/*.lean`), a call from a state satisfying `Inv` and the contract's `requires`:
  1. **has no undefined behaviour** (`C99.Sem.Safe`): no reachable state steps to `RunState.ub`;
  2. **terminates** (`C99.Sem.TerminatesSafely`) whenever the OS read budget is finite (and, for `inflateBack`, the user callbacks are safe); with an unbounded budget only item 1 is claimed;
  3. **respects its frame and leaks nothing**: memory outside the contract's `modifies` set, the library-owned blocks and `errno` / `strerror` is unchanged, every new heap block is tracked, and when the last handle is closed no library-owned block remains;
  4. re-establishes `Inv` and the contract's `ensures`.

One checked `example` per contract is in [`lean/projects/Zlib/Proof/Libz/`](../lean/projects/Zlib/Proof/Libz/FinalLedger.lean).

**Not claimed.** Functional correctness of the compressed or decompressed data. Custom allocators (only `zalloc == NULL`, `zfree == NULL`). Concurrent use. The 9 undocumented exports (`deflateResetKeep`, `get_crc_table`, `gzvprintf`, `inflateCodesUsed`, `inflateResetKeep`, `inflateSyncPoint`, `inflateUndermine`, `inflateValidate`, `zError`) are translated and compiled (95 exports in total) but have no public contract of their own.

## 2. What is trusted

| Trusted | Size | Why it is believable |
| --- | --- | --- |
| The model. The machine: [`Int.lean`](../lean/framework/Machine/Int.lean), [`Mem.lean`](../lean/framework/Machine/Mem.lean), [`Libc.lean`](../lean/framework/Machine/Libc.lean). The C language: [`BitField.lean`](../lean/framework/C99/BitField.lean), [`AST.lean`](../lean/framework/C99/AST.lean), [`Semantics.lean`](../lean/framework/C99/Semantics.lean), [`Threads.lean`](../lean/framework/C99/Threads.lean), [`EmitC.lean`](../lean/framework/C99/EmitC.lean) | 2,416 lines (limit 3,000) | Small, and knows nothing about zlib (`make check` rejects zlib identifiers in it). |
| The contract vocabulary, shared by every project: the contract record [`Contract.lean`](../lean/framework/C99/Contract.lean) (22) and [`Spec.lean`](../lean/framework/C99/Spec.lean) (132: readable, writable, frame, leak, the state that calls a function) | 156 lines (limit 160) | Knows nothing about zlib either. |
| zlib's statement: [`Contract.lean`](../lean/projects/Zlib/Contract.lean) (206: streams, `gzFile`s) and [`Safety.lean`](../lean/projects/Zlib/Safety.lean) (177: the goal) | 383 lines (limit 400) | Short enough to read; the contracts are checked against `zlib.h` (86/86 functions, ABI signatures). |
| The Lean kernel | | Replayed in a fresh kernel (`make check`) and re-checked by [con-leche](https://github.com/leanprover/con-leche), an independent checker with a machine-checked consistency proof (`make check-external`). con-leche's `.olean` parser, the Lean compiler and runtime remain trusted. |
| That the Lean sources are zlib | | `make binary-equal`: the C printed from the Lean sources compiles to the same bytes as patched zlib, for all 15 object files and `libz.a`, with layout `_Static_assert`s for 10 ABI structs (163 fields). |
| The C compiler and the libc / kernel behind the model | | Not verified. [`Libc.lean`](../lean/framework/Machine/Libc.lean) models only what safety needs of `malloc`, `free`, `memcpy`, `read`, `write`, `lseek`, `vsnprintf` (rejecting `%n`) and friends. |

`make check` also enforces: no `sorry` and no `axiom` in any source file, and no axiom other than the three standard ones reachable from any declaration of the proof.

## 3. Manual Undefined-Behavior Exceptions

`zlibPointerConfig` in [`lean/projects/Zlib/Safety.lean`](../lean/projects/Zlib/Safety.lean#L16-L17) enables three permissive `PointerConfig` flags in [`lean/framework/C99/Semantics.lean`](../lean/framework/C99/Semantics.lean#L16-L20). Any safety theorem proven under `zlibPointerConfig` relies on Clang preserving these runtime behaviors at the cited call sites:

| Flag / Rule | Runtime Semantics & Guard | Patched zlib & Lean Call Sites | Effect on Safety Claim |
| --- | --- | --- | --- |
| `allowAddZeroAny = true` | In [`evalPtrAdd`](../lean/framework/C99/Semantics.lean#L126-L136), when `idx == 0` and `p` is `.null` or any `.ptr b off`, pointer addition returns `some p` without checking block liveness (`m.blocks b`) or offset bounds (`0 ≤ off ≤ blk.size`). In [`stepExprPure`](../lean/framework/C99/Semantics.lean#L505-L525) (`.assignRhsF`), when `op ∈ {.addEq, .subEq}` on a writable, in-bounds, aligned, non-const pointer lvalue with RHS integer `0` and `readVal = none`, the compound assignment is a no-op returning `.undef` without modifying `m`. | `gzseek64` (`build/reference/gzlib.c:435`, [`lean/projects/Zlib/Code/gzlib.c.lean`](../lean/projects/Zlib/Code/gzlib.c.lean#L304)) and `gz_skip_have` (`build/reference/gzread.c:315`, [`lean/projects/Zlib/Code/gzread.c.lean`](../lean/projects/Zlib/Code/gzread.c.lean#L248)) execute `state->x.next += n;` when `n == 0` and `x.next` is `NULL`, uninitialized (`malloc`), or refers to a previously expired caller buffer. `inflateSync` (`build/reference/inflate.c:1302`, [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L1023)) executes `strm->next_in += len;` with `len == 0` when the caller passes `avail_in == 0`, which the contract allows with `next_in` `NULL` or stale. | Excludes `RunState.ub` on zero-offset pointer arithmetic in `gz*` read/seek paths; any compiler-introduced trap/poison on `NULL + 0`, uninitialized `p += 0`, or dangling `p + 0` sits outside the Lean guarantee. |
| `allowNullDiffNull = true` | In [`evalPtrDiff`](../lean/framework/C99/Semantics.lean#L138-L150), `NULL - NULL` matches `.null, .null` and returns `some (.int .i64 0)` (matching C++, whereas C17/C23 leave `NULL - NULL` undefined); non-null distinct-block or out-of-bounds subtraction still steps to `ub`. | `compress2_z` (`build/reference/compress.c:63`, [`lean/projects/Zlib/Code/compress.c.lean`](../lean/projects/Zlib/Code/compress.c.lean#L63)) evaluates `stream.next_out - dest` at exit when caller passes `dest == NULL` and `*destLen == 0`. | Excludes `RunState.ub` for zero-capacity `compress*` calls with `dest == NULL`; assumes target compiler evaluates `NULL - NULL` to `0`. |
| `allowUndefUIntRead = true` | In [`undefUIntDeref?`](../lean/framework/C99/Semantics.lean#L629-L639) and [`Step.readUndefInt`](../lean/framework/C99/Semantics.lean#L649-L653), dereferencing an aligned, in-bounds, non-conflicting pointer to an unsigned integer type (`!k.signed`) whose bytes contain only `.byte _` or `.undef` (never `.ptrFrag`/`.fnFrag`) nondeterministically yields every possible `v : BitVec k.bits`. | `slide_hash` (`build/reference/deflate.c`, [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L69)) loops `m = *--p; *p = (Pos)(m >= wsize ? m - wsize : NIL);` across all `wsize` `u16` entries of `s->prev` allocated via `zcalloc` → `malloc` (`lean/projects/Zlib/Code/zutil.c.lean#L77`), including entries never yet written by `INSERT_STRING`. | Excludes `RunState.ub` on reading indeterminate `unsigned short` heap bytes in `slide_hash` while remaining sound against every concrete 16-bit value (`∀ v : BitVec 16`); assumes Clang does not treat uninitialized `Pos` reads in `slide_hash` as LLVM `poison` reaching UB. |

**The flags are global, the list of sites is not proved complete.** The theorem is stated under `zlibPointerConfig`, so the permissive rules are available at every pointer operation of the library, not only at the sites above. The table lists the sites known to need them; nothing in the proof singles them out. The complete list would be obtained by guarding these sites in the C source and re-checking the whole proof with the flags off: every proof that then fails is a site.

### Additional Source-Level Modeling Boundaries

- **Implementation-defined signed right-shift (`>>`)**: Following C99/C17 §6.5.7/5 on x86-64 LP64 Clang, [`evalIntBinary`](../lean/framework/C99/Semantics.lean#L172-L185) models signed right-shift `>>` on negative operands as two's-complement arithmetic right-shift (`BitVec.sshiftRight`) while retaining UB (`0 ≤ i1`) for signed left-shift `<<` (exercised by `state->flags >> 9` at [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L498) and `value >>= put` at [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L533)).
- **Strict aliasing / word-braid checksums**: [`Machine.Mem`](../lean/framework/Machine/Mem.lean) models memory as untyped byte arrays without C effective-type tags. In [`crc32_z`](../lean/projects/Zlib/Code/crc32.c.lean#L169-L249), aligned word-sized pointer casts (`(z_word_t const *)buf`) assume target compliance under Clang's LP64 ABI / `-fno-strict-aliasing` or compiler code generation verified via `make binary-equal`.
- **Variadic arguments (`gzprintf`)**: [`Libc.ExtOk`](../lean/framework/Machine/Libc.lean#L93-L113) requires a NUL-terminated format string without `%n` (`SafeFmtString`) for `snprintf`/`vsnprintf`, without type-checking C variadic argument conversions at runtime; callers of [`gzprintf`](../lean/projects/Zlib/Code/gzwrite.c.lean#L421-L426) must supply format-matching variadic arguments.
- **`deflatePrime` unbuffered-symbol precondition (`zlib.h:825–829`)**: Per `zlib.h`, [`deflatePrime`](../lean/projects/Zlib/Code/deflate.c.lean#L503-L506) may only be called right after `deflateInit*`/`deflateReset*` or after `deflate(..., Z_BLOCK)` when no symbols remain buffered in `sym_buf` (`strm->state->sym_next == 0`), preventing `pending_buf` bit insertion from overwriting `sym_buf` (`pending_buf + lit_bufsize`).
- **Unsequenced accesses.** Ordinary binary operators evaluate their left operand first. At binary entry the machine rejects a direct read of a named scalar when the other operand increments or decrements that same name or assigns a literal to it. Parentheses preserve this check. A read after an earlier write is checked against the byte ranges in `ModSet`. Both `i + i++` and `i++ + i` therefore reach UB, while `i = i + 1` can store the sum. The machine still has no general read history across unsequenced operands. For example, with `p == q`, a read through `*p` can escape detection before a write through `(*q)++` in `*p + (*q)++`. Function arguments and nested expressions also require a general treatment. See [the expression transitions](../lean/framework/C99/Semantics.lean) and [the sequencing regressions](../lean/framework/C99/Proof/Sequencing.lean).


## libpsl formal safety goals

[`Libpsl.Spec.Goal.libpsl_safety`](../lean/projects/Libpsl/Safety.lean) is the canonical public
statement. It combines [`Goal.lookup_safety`](../lean/projects/Libpsl/SequentialSafety.lean), the
sequential `src/psl.c` API goal, and `Goal.concurrent_read_safety`. The lookup unit has its own
`lookupFiles` initialization; the API and concurrent goals use `allFiles` and strict pointer rules.
The statements are in place, but no whole-library theorem proves this conjunction yet.

The concurrent goal ranges over every nonempty finite `ThreadPool` cohort, with each reader using
one of the three counter or five domain-query source contracts. Every thread starts in its actual
`callState`; the selected contract's precondition and typed arguments hold in the common entry
memory. Caller buffers and the live context remain protected, and each thread has writable errno
and optional strerror storage disjoint from other TLS cells and protected blocks. The shared handle
is either the initialized `builtin_psl` global or a context returned by an actual loader call whose
source postcondition established it and whose validity continues through a sequential API history.
Every finite scheduler trace must avoid `ub`, preserve the designated source blocks, and establish
the source postcondition for each returned reader. A `psl_free` call is permitted only after every
reader control has returned.

`C99.ThreadPool.Step` records small-step interleavings but not memory-access events. This goal
therefore claims interleaving safety and block preservation; unchanged bytes alone do not establish
C11 data-race freedom.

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
and exposes 22 public entry points. Each public declaration in [psl.c](../lean/projects/Libpsl/Code/src/psl.c.lean)
has a contract. [Partial.lean](../lean/projects/Libpsl/Proof/Partial.lean) collects the results
checked so far, including the [lookup-unit theorem](../lean/projects/Libpsl/Proof/LookupFile.lean)
for `LookupStringInFixedSet` and `GetUtfMode`. The audit reports the whole library as translated.

The fidelity gate compiles the same emitted Lean C units and ABI `_Static_assert`s with pinned
Clang 18 and CompCert, and compares the resulting archive bytes against the pinned patched
upstream build. The symbol boundary differs slightly between compilers: Clang's glibc headers
inline `atoi` through `strtol`, while CompCert retains the `atoi` call. The two CompCert-visible
lookup-unit internal functions are also represented in its archive symbol view. `stat64` and
`fopen64` are the platform aliases used by this x86-64 glibc build. The external contract below
therefore treats `atoi`/`strtol` as the same decimal conversion boundary, with glibc's defined
wrapping behavior on overflow as an assumption of the validated platform.

The installed header and the archive's external symbol set are checked against the public API and
the 20 modeled glibc/POSIX imports below. The whole-library safety proof is pending. The binary checks use the system glibc headers. The allocator contracts preserve the thread's errno cell identity and read budget, and permit a failed allocation to write `ENOMEM` to that cell.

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

### B. Pragmatic Systems-C / ISO C2y (WG14 N3322) Behaviors — Modeled Without Upstream Patching

- Zero-offset pointer arithmetic (`NULL + 0`, `p += 0`), `NULL - NULL == 0`, and zero-length buffer calls (`memcpy`/`memmove`/`memset`/`memcmp` with `n == 0`, adopted in ISO C2y WG14 N3322).
- Freeze-style universal nondeterminism (`∀ v`) for benign uninitialized integer reads where audited, untyped byte reinterpretation (`-fno-strict-aliasing`), and two's-complement arithmetic signed right-shift (`>>`).
- Planned concrete Layer 1 upgrades: VIP exposed-block `int ↔ ptr` provenance, undef-tolerant bit-field RMW, and byte-footprint C11 Data-Race Freedom in [`C99/Threads.lean`](../lean/framework/C99/Threads.lean).

### C. Open Model Discrepancies

- **Unsequenced indirect accesses.** The checked relation compares scalar bit ranges across the two operands of ordinary binary operators, the target address and value of an assignment, the base and index of a subscript, and the function designator and arguments of a call. A compound assignment compares the read of its destination’s old value against the right operand. The checker records the final assignment store or subscript load in any enclosing operands after both inner operands have finished. A short-circuited branch contributes no events, and a callee body has its own history. The core write set also checks byte ranges, so a read following a write to a different bit-field in the same byte can still be rejected. The emitted zlib C also passes Clang’s `-Wunsequenced` check. [Checked expression steps](../lean/framework/C99/Sequencing.lean) · [Compiler gate](../scripts/verify.sh)

  The theorem `safe_iff` characterizes checked safety as ordinary safety plus the absence of reachable operand conflicts. The theorem `exists_coreSafe_checkedUnsafe` proves that the ordinary model accepts `*p + (*q)++` when both pointers refer to the same initialized integer and the checked relation reaches UB. The theorem `assignment_and_subscript_reach_ub` establishes the same distinction for `a[i] = i++`, `(a + i)[i++]` with a separate array and index, and `i += (i++, 0)`. The assignment `i = i + 1` remains valid. [C99 §6.5, §6.5.2.1 and §6.5.16](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1256.pdf)

  The whole-library goal includes checked safety for eight public calls under their existing contracts. The arithmetic certificate checks the initializer and both return branches of `compressBound_z` for every 64-bit input length. The `compressBound` wrapper proof resolves that callee and resumes the caller’s cast and overflow test. The `zlibCompileFlags` proof follows its local assignment and four compound assignments. [Public goal](../lean/projects/Zlib/Safety.lean) · [Checked public contracts](../lean/projects/Zlib/Proof/Libz/Sequencing.lean)

  A common certificate checks the translated bodies of `zlibVersion`, `gzeof`, `gztell64`, `gzbuffer` and `gzerror`, including the allocation of returned string literals. It follows every possible condition, field address and return branch. It covers the store through `state->want` and the optional store through `*errnum`. Both operands of each store are read-only, and the destination is written after both operands finish. The certificate allows arbitrary pointer aliases. The theorem `checkedOperandAPIs_coverQueries` checks the linked translation units and establishes that every public function accepted by this certificate appears in the checked set. All 86 contracts retain their ordinary-step guarantees. The remaining 78 public paths still require checked conflict proofs. [Query certificate](../lean/framework/C99/Proof/SequencingQuery.lean) · [Translated gzip functions](../lean/projects/Zlib/Code/gzlib.c.lean)

- **Existing `libpsl` concurrent goal vs. C11 DRF:** [`C99/Threads.lean`](../lean/framework/C99/Threads.lean) now defines redex-based byte-footprint tracking (`AccessFootprint`, `stepFootprint`, `extFootprint`), ISO C11 §5.1.2.4 conflict detection (`HasDataRace`), and `ThreadPool.DRFSafe`, connected to fractional ownership via [`SepLogic/PCM/DRF.lean`](../lean/framework/SepLogic/PCM/DRF.lean). `libpsl`'s existing `Goal.concurrent_read_safety` still targets `ThreadPool.Step` interleaving safety and can be upgraded to `ThreadPool.DRFSafe` via `pcm_shared_readonly_table_drf_safe`.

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

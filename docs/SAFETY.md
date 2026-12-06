# What is proved and what is trusted

## 1. What is proved

For two libraries the goal covers every public function of the pinned build: zlib (this section to §3) and libpsl ([below](#libpsl-formal-safety-goals)). The two statements do not say the same thing; each is described with its limits. Every other project has a theorem about some of its functions, counted in [ROADMAP.md](ROADMAP.md#3-the-libraries). Known weaknesses of the statements are in [ISSUES.md](ISSUES.md#2-statements-weaker-than-their-description).

[`Zlib.Proof.LibzAsm.libz_safety`](../lean/projects/Zlib/Proof/Libz/FinalTheorem.lean) proves [`Zlib.Spec.Goal.libz_safety`](../lean/projects/Zlib/Safety.lean) with no hypotheses. It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

The statement is about patched zlib (`1.4.0.1-motley`: commit `617e19a8` plus [`patches/zlib.patch`](../patches/zlib.patch); the commit is pinned in [`lakefile.toml`](../lakefile.toml), `[upstream.zlib]`), built as the default static library for x86-64 Linux (LP64).

It has this shape. There is an invariant `Inv` over the client's view of open streams and files, the set of library-owned heap blocks, the memory and the OS state, such that:

- `Inv` holds after library initialisation, with no stream open and nothing allocated.
- `Inv` survives anything a well-behaved client does between calls (`ClientFrame`): changing its own buffers, allocating and freeing its own memory, changing the read budget, interleaving calls on several streams and `gzFile`s. The client may not touch library-owned blocks, read-only globals, `errno`, the `strerror` buffer, or a stream's internal pointers (`state`, `zalloc`, `zfree`, `opaque`).
- For each of the 86 documented `zlib.h` functions, the theorem covers calls satisfying the invariant, the source contract and the caller obligations, including those on user callbacks. [Contract collection](../lean/projects/Zlib.lean) · [Call obligations](../lean/projects/Zlib/Safety.lean)

  1. With any OS read budget, **every execution avoids undefined behaviour**. No finite sequence of modeled steps reaches `RunState.ub` (`C99.Sem.Safe`).
  2. If the initial OS read budget is finite, **at least one execution returns**. The predicate `C99.Sem.TerminatesSafely` adds this return witness to `Safe`. Other nondeterministic executions may diverge under this definition. [Semantic definitions](../lean/framework/C99/Semantics.lean)
  3. With any budget, **every return** satisfies the contract's `ensures` and re-establishes `Inv`. Existing blocks outside the call's permitted writes are unchanged. The new ownership set tracks every newly allocated heap block still live on return and is empty when the client view is empty. [`ContractCallSafe`](../lean/projects/Zlib/Safety.lean)

One checked `example` per contract is in [`lean/projects/Zlib/Proof/Libz/`](../lean/projects/Zlib/Proof/Libz/FinalLedger.lean).

**What the three items mean exactly.**

- *Termination.* `C99.Sem.TerminatesSafely prog cfg ext s0` is `Safe prog cfg ext s0 ∧ ∃ v m os, Star (Step prog cfg ext) s0 (.returned v m os)`: no execution reaches undefined behaviour, and some execution returns. The semantics is nondeterministic (the result of `read`, a failing `malloc`, the undefined read of §3), so the clause does not say that every execution returns. In zlib it is claimed only under `os.readBudget.isSome`.
- *Frame.* `C99.Spec.FramePreserved m m' allowed` is per allocation, not per byte. `allowed` is a set of block identifiers. A block present before the call and outside `allowed` is unchanged; a block that is new and outside `allowed` is a read-only global. A contract's `modifies p` puts the whole block of `p` into `allowed` (`C99.Spec.writes`), so a write to another byte of that allocation does not violate the frame.
- *Leak.* `C99.Spec.NoHeapLeak m m' owned'` says that every heap block of `m'` either was present in `m` or is in `owned'`. It concerns the blocks allocated by the call. It does not say that a block the library owned before the call is still tracked afterwards.

**Not claimed.** Functional correctness of the compressed or decompressed data. Custom allocators (only `zalloc == NULL`, `zfree == NULL`). Concurrent use. The 9 undocumented exports (`deflateResetKeep`, `get_crc_table`, `gzvprintf`, `inflateCodesUsed`, `inflateResetKeep`, `inflateSyncPoint`, `inflateUndermine`, `inflateValidate`, `zError`) are translated and compiled (95 exports in total) but have no public contract of their own.

## 2. What is trusted

| Trusted | Size limit | Why it is believable |
| --- | --- | --- |
| The model. The machine: [`Int.lean`](../lean/framework/Machine/Int.lean), [`Mem.lean`](../lean/framework/Machine/Mem.lean), [`Libc.lean`](../lean/framework/Machine/Libc.lean). The C language: [`BitField.lean`](../lean/framework/C99/BitField.lean), [`AST.lean`](../lean/framework/C99/AST.lean), [`Semantics.lean`](../lean/framework/C99/Semantics.lean), [`Threads.lean`](../lean/framework/C99/Threads.lean), [`EmitC.lean`](../lean/framework/C99/EmitC.lean). The two umbrella modules `Machine.lean` and `C99.lean` are counted with them | 3,000 lines (`maxModelLoc`) | Small, and knows nothing about zlib (`make check` rejects zlib identifiers in it). |
| The contract vocabulary, shared by every project: the contract record [`Contract.lean`](../lean/framework/C99/Contract.lean) and [`Spec.lean`](../lean/framework/C99/Spec.lean) (readable, writable, frame, leak, the state that calls a function) | 160 lines (`maxVocabularyLoc`) | Knows nothing about zlib either. |
| zlib's statement: [`Contract.lean`](../lean/projects/Zlib/Contract.lean) (streams, `gzFile`s) and [`Safety.lean`](../lean/projects/Zlib/Safety.lean) (the goal) | 400 lines (`maxStatementLoc`) | Short enough to read; the contracts are checked against `zlib.h` (86/86 functions, ABI signatures). |
| The Lean kernel | | `make check` exports the theorem with everything it depends on and replays it in a fresh kernel (`CHECK_FRESH_MODE=full` replays every module of the proof instead). `make check-external` re-checks it with [con-leche](https://github.com/leanprover/con-leche), an independent checker with a machine-checked consistency proof. con-leche's `.olean` parser, the Lean compiler and runtime remain trusted. |
| That the Lean sources are zlib | | `make binary-equal`: the C printed from the Lean sources compiles to the same bytes as patched zlib, for all 15 object files and `libz.a`, with layout `_Static_assert`s for 10 ABI structs (163 fields). |
| The C compiler and the libc / kernel behind the model | | Not verified. [`Libc.lean`](../lean/framework/Machine/Libc.lean) models only what safety needs of `malloc`, `free`, `memcpy`, `read`, `write`, `lseek`, `vsnprintf` (rejecting a literal `%n`) and friends. |

`lake exe zlib check-tcb` prints the current size of each of the first three rows next to its limit. The limits and the file lists are in [`C99/Tool.lean`](../lean/framework/C99/Tool.lean) (`modelFiles`, `vocabularyFiles`) and in each project's `Tool.lean` (`statementFiles`); what they leave uncounted is in [ISSUES.md](ISSUES.md#1-gates-and-ci), G7.

`make check` also enforces: no `sorry` and no `axiom` in any source file, and no axiom other than the three standard ones reachable from any declaration of the proof.

For a direct array member such as `s.a[i]` or `p->a[i]`, the subscript frames carry the declared extent of the selected array. Given `T a[N]`, reading or assigning an element requires `0 ≤ i < N`. Taking its address permits `i = N`. A nested subscript checks the selected row's extent. A pointer obtained by decay still carries its allocation identity and byte offset. An explicit dereference such as `*(s.a + i)` and a later use of a saved pointer are checked against that allocation. [Expression semantics](../lean/framework/C99/Semantics.lean) · [Executable bounds checks](../lean/framework/C99/DSL/Smoke.lean)

## 3. Manual Undefined-Behavior Exceptions

`zlibPointerConfig` in [`lean/projects/Zlib/Safety.lean`](../lean/projects/Zlib/Safety.lean#L16-L17) enables three permissive `PointerConfig` flags in [`lean/framework/C99/Semantics.lean`](../lean/framework/C99/Semantics.lean#L16-L20). Any safety theorem proven under `zlibPointerConfig` relies on Clang preserving these runtime behaviors at the cited call sites:

| Flag / Rule | Runtime Semantics & Guard | Patched zlib & Lean Call Sites | Effect on Safety Claim |
| --- | --- | --- | --- |
| `allowAddZeroAny = true` | In [`evalPtrAdd`](../lean/framework/C99/Semantics.lean#L133-L143), when `idx == 0` and `p` is `.null` or any `.ptr b off`, pointer addition returns `some p` without checking block liveness (`m.blocks b`) or offset bounds (`0 ≤ off ≤ blk.size`). In [`stepExprPure`](../lean/framework/C99/Semantics.lean#L744-L762) (`.assignRhsF`), when `op ∈ {.addEq, .subEq}` on a writable, in-bounds, aligned, non-const pointer lvalue with RHS integer `0` and `readVal = none`, the compound assignment is a no-op returning `.undef` without modifying `m`. | `gzseek64` (`build/reference/gzlib.c:435`, [`lean/projects/Zlib/Code/gzlib.c.lean`](../lean/projects/Zlib/Code/gzlib.c.lean#L304)) and `gz_skip_have` (`build/reference/gzread.c:315`, [`lean/projects/Zlib/Code/gzread.c.lean`](../lean/projects/Zlib/Code/gzread.c.lean#L248)) execute `state->x.next += n;` when `n == 0` and `x.next` is `NULL`, uninitialized (`malloc`), or refers to a previously expired caller buffer. `inflateSync` (`build/reference/inflate.c:1304`, [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L1025)) executes `strm->next_in += len;` with `len == 0` when the caller passes `avail_in == 0`, which the contract allows with `next_in` `NULL` or stale. | Excludes `RunState.ub` on zero-offset pointer arithmetic in `gz*` read/seek paths; any compiler-introduced trap/poison on `NULL + 0`, uninitialized `p += 0`, or dangling `p + 0` sits outside the Lean guarantee. |
| `allowNullDiffNull = true` | In [`evalPtrDiff`](../lean/framework/C99/Semantics.lean#L145-L157), `NULL - NULL` matches `.null, .null` and returns `some (.int .i64 0)` (matching C++, whereas C17/C23 leave `NULL - NULL` undefined); non-null distinct-block or out-of-bounds subtraction still steps to `ub`. | `compress2_z` (`build/reference/compress.c:63`, [`lean/projects/Zlib/Code/compress.c.lean`](../lean/projects/Zlib/Code/compress.c.lean#L63)) evaluates `stream.next_out - dest` at exit when caller passes `dest == NULL` and `*destLen == 0`. | Excludes `RunState.ub` for zero-capacity `compress*` calls with `dest == NULL`; assumes target compiler evaluates `NULL - NULL` to `0`. |
| `allowUndefUIntRead = true` | In [`undefUIntDeref?`](../lean/framework/C99/Semantics.lean#L788-L798) and [`Step.readUndefInt`](../lean/framework/C99/Semantics.lean#L936-L940), dereferencing an aligned, in-bounds, non-conflicting pointer to an unsigned integer type (`!k.signed`) whose bytes contain only `.byte _` or `.undef` (never `.ptrFrag`/`.fnFrag`) nondeterministically yields every possible `v : BitVec k.bits`. | `slide_hash` (`build/reference/deflate.c`, [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L69)) loops `m = *--p; *p = (Pos)(m >= wsize ? m - wsize : NIL);` across all `wsize` `u16` entries of `s->prev` allocated via `zcalloc` → `malloc` (`lean/projects/Zlib/Code/zutil.c.lean#L77`), including entries never yet written by `INSERT_STRING`. | Excludes `RunState.ub` on reading indeterminate `unsigned short` heap bytes in `slide_hash` while remaining sound against every concrete 16-bit value (`∀ v : BitVec 16`); assumes Clang does not treat uninitialized `Pos` reads in `slide_hash` as LLVM `poison` reaching UB. |

**The flags are global, the list of sites is not proved complete.** The theorem is stated under `zlibPointerConfig`, so the permissive rules are available at every pointer operation of the library, not only at the sites above. The table lists the sites known to need them; nothing in the proof singles them out. The complete list would be obtained by guarding these sites in the C source and re-checking the whole proof with the flags off: every proof that then fails is a site.

### Additional Source-Level Modeling Boundaries

- **Implementation-defined signed right-shift (`>>`)**: Following C99/C17 §6.5.7/5 on x86-64 LP64 Clang, [`evalIntBinary`](../lean/framework/C99/Semantics.lean#L179-L195) models signed right-shift `>>` on negative operands as two's-complement arithmetic right-shift (`BitVec.sshiftRight`) while retaining UB (`0 ≤ i1`) for signed left-shift `<<` (exercised by `state->flags >> 9` at [`lean/projects/Zlib/Code/inflate.c.lean`](../lean/projects/Zlib/Code/inflate.c.lean#L500) and `value >>= put` at [`lean/projects/Zlib/Code/deflate.c.lean`](../lean/projects/Zlib/Code/deflate.c.lean#L533)).
- **Strict aliasing / word-braid checksums**: [`Machine.Mem`](../lean/framework/Machine/Mem.lean) models memory as untyped byte arrays without C effective-type tags. In [`crc32_z`](../lean/projects/Zlib/Code/crc32.c.lean#L192), aligned word-sized pointer casts (`(z_word_t const *)buf`) assume target compliance under Clang's LP64 ABI / `-fno-strict-aliasing` or compiler code generation verified via `make binary-equal`.
- **Variadic arguments (`gzprintf`)**: The `snprintf`/`vsnprintf` rules of [`Libc.ExtOk`](../lean/framework/Machine/Libc.lean#L202-L222) require a NUL-terminated format string without `%n` ([`printfFmtOk`](../lean/framework/Machine/Libc.lean#L87-L90), `SafeFmtString` in contracts), without type-checking C variadic argument conversions at runtime; callers of [`gzprintf`](../lean/projects/Zlib/Code/gzwrite.c.lean#L421-L423) must supply format-matching variadic arguments.
- **`deflatePrime` precondition (`zlib.h:822–826`)**: `zlib.h` says that the function "can only be used for raw deflate, and must be used before the first deflate() call after a deflateInit2() or deflateReset()". The contract of [`deflatePrime`](../lean/projects/Zlib/Code/deflate.c.lean#L503-L505) states this as `raw_deflate_initial` (`Zlib.Spec.RawDeflateInitial`: the state's `wrap` is 0 and its `status` is 42, `INIT_STATE`). The contract names internal fields; that is recorded in [ISSUES.md](ISSUES.md#2-statements-weaker-than-their-description), S5.

### Open issues of the model

The exceptions above are the decisions taken on purpose. Other places where the model defines what C17 leaves undefined, or where the printed C and the model can differ without `make binary-equal` noticing, are open issues. They are kept in [ISSUES.md §3](ISSUES.md#3-the-trusted-model) and not repeated here; an entry moves into this section when it is decided, not when it is found.

## libpsl formal safety goals

[`Libpsl.Proof.libpsl_safety`](../lean/projects/Libpsl/Proof.lean) proves
[`Libpsl.Spec.Goal.libpsl_safety`](../lean/projects/Libpsl/Safety.lean) for the pinned
`-Druntime=no` build. The goal is `Goal.sequential_safety ∧ Goal.concurrent_read_safety`, and
`Goal.sequential_safety` is `Goal.lookup_safety ∧ Goal.api_safety`. All three parts use strict
pointer rules (`strictPointerConfig`: none of the exceptions of §3).
[Sequential statement](../lean/projects/Libpsl/SequentialSafety.lean) ·
[Concurrent statement](../lean/projects/Libpsl/ConcurrentSafety.lean)

| Part | Program and external calls | Functions | What it says |
| --- | --- | --- | --- |
| `Goal.lookup_safety` | the lookup unit alone (`lookupFiles`), with the libc model `Libc.ExtStep` | `LookupStringInFixedSet`, `GetUtfMode` | `Safe`, `TerminatesSafely`, and on every return the postcondition and the frame; also after any finite history of such calls and caller memory operations |
| `Goal.api_safety` | the whole archive (`allFiles`), with any external handler that satisfies `Libpsl.External.RuntimeContracts` | the 22 exported functions of `src/psl.c` | `Safe`, and on every return the postcondition and the frame (`ApiCallSafeAt`); also after any finite sequential history of calls and client memory operations (`ApiAction`) |
| `Goal.concurrent_read_safety` | the same | interleavings of the eight reader functions (three counters, five domain queries) on one shared handle | no thread reaches `ub`, the designated source blocks are unchanged, each reader that has returned meets its postcondition; once all readers have returned, a `psl_free` call has an execution that returns and meets its postcondition |

What the goal does not say:

- **No termination and no leak clause for the API calls.** `ApiCallSafeAt` has no `TerminatesSafely` conjunct and no `NoHeapLeak` conjunct: the 22 API functions are not claimed to return, and nothing is said about the heap blocks a call leaves allocated. The statement gives the reason for the first: the stdio contracts permit streams with no finite input bound.
- **The external functions are assumed.** `Goal.api_safety` and `Goal.concurrent_read_safety` hold for every external handler satisfying `Libpsl.External.RuntimeContracts`, the contracts of the 20 libc functions [below](#libpsl-external-contracts). The repository has no theorem that some handler satisfies them ([ISSUES.md](ISSUES.md#2-statements-weaker-than-their-description), S3).
- **Concurrency covers readers only.** The concurrent goal ranges over the eight reader functions. Loaders and `psl_free` are sequential: `psl_free` is considered only after every reader has returned. The goal does not claim that readers return, and it does not claim C11 data-race freedom.
- **One contracted function is outside the goal.** `psl_strdup` is internal (not exported), carries a contract, and is not in `Libpsl.apiContracts`.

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

The scheduler relation of this goal is `C99.Sem.ThreadPool.Step`, which interleaves small steps
and records no memory-access events. The goal therefore claims interleaving safety and block
preservation; unchanged bytes alone do not establish C11 data-race freedom. The race predicates
of [`Threads.lean`](../lean/framework/C99/Threads.lean) (`ThreadPool.HasDataRace`,
`ThreadPool.DRFSafe`) do not occur in it.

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
has a contract; `Libpsl.apiContracts` in [Libpsl.lean](../lean/projects/Libpsl.lean) collects the 22.
The external functions the archive imports are declared in
[Libc.lean](../lean/projects/Libpsl/Code/Libc.lean), and the contracts assumed of them are under
[External/](../lean/projects/Libpsl/External/Runtime.lean).

The fidelity gate compiles the same emitted Lean C units and ABI `_Static_assert`s with pinned
Clang 18 and CompCert, and compares the resulting archive bytes against the pinned patched
upstream build. The symbol boundary differs slightly between compilers: Clang's glibc headers
inline `atoi` through `strtol`, while CompCert retains the `atoi` call. The two CompCert-visible
lookup-unit internal functions are also represented in its archive symbol view. `stat64` and
`fopen64` are the platform aliases used by this x86-64 glibc build. The external contract below
therefore treats `atoi`/`strtol` as the same decimal conversion boundary, with glibc's defined
wrapping behavior on overflow as an assumption of the validated platform.

The installed header and the archive's external symbol set are checked against the public API and
the 20 modeled glibc/POSIX imports below. The binary checks use the system glibc headers. The allocator contracts preserve the thread's errno cell identity and read budget, and permit a failed allocation to write `ENOMEM` to that cell.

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

Every patch item of the libraries reviewed so far has a row in [PATCHES.md](PATCHES.md) with its class against this section and the decision taken; where that class differs from an example of the category table below, [ISSUES.md §4](ISSUES.md#4-upstream-patches) (P8) records it.

### Trust Boundaries: Which Inputs Are Hostile

A condition is patched only when an input the library must tolerate can violate it. Every input of a public function belongs to one channel, decided from the upstream header, manual or governing RFC. The channel decides whether a violated condition is a defect of the library or an obligation of its caller:

| Channel | Examples | Treatment |
| --- | --- | --- |
| **1. Untrusted data** | Bytes from a peer, the network or a file: compressed streams, protocol frames, context-establishment and per-message tokens, names, certificates, BER/ASN.1. A file the library opens itself, configuration included, is in this channel: the model does not constrain what `read` returns. | Arbitrary. No `requires` beyond the validity of the buffer. An out-of-bounds access, a failed `assert` or an `abort` that such data can reach is a defect (Category E): patch it. |
| **2. Caller arguments** | Handles, flags, lengths, option values, the order of calls. | The caller follows the documentation. Each restriction is a `requires` citing the header, the manual, or the upstream `assert` that states it. Not patched. |
| **3. State the library produced** | Handles returned by its constructors; serialized state that the documentation restricts to a matching implementation and a trusted source. | An invariant of the library: the `requires` says the value was produced by the library and not modified since. Not patched. |
| **4. Application callbacks** | Allocators, I/O and event callbacks. | They follow their documented return contract, stated once on the function-pointer type. Not patched. |
| **5. Environment** | libc, pthread, `iconv`. | Assumptions of the model, listed in [§2](#2-what-is-trusted). |

Data does not change channel by passing through an argument: a `gss_buffer_t` holding a token received from a peer (`gss_accept_sec_context`, `gss_unwrap`) is channel 1, and the same type holding an interprocess token (`gss_import_sec_context`) is channel 3. An interprocess token carries the session keys, the application must protect it in transit and hand it only to trustworthy processes (RFC 2743 §2.2.8, RFC 2744 §3.8 and §5.14), and MIT krb5 supports it only between matching implementations (`doc/appdev/gssapi.rst`, "Importing and exporting credentials"); whoever can alter it already holds the keys. `kg_ctx_internalize` is therefore not patched to validate it.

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

What the model accepts is selected per project by its `PointerConfig` ([`Semantics.lean`](../lean/framework/C99/Semantics.lean)). zlib's statement enables the three flags of §3. The statement of every other project sets all three to `false`.

- Zero-offset pointer arithmetic (`NULL + 0`, `p += 0`) under `allowAddZeroAny`, and `NULL - NULL == 0` under `allowNullDiffNull` (adopted in ISO C2y, WG14 N3322).
- Freeze-style universal nondeterminism (`∀ v`) for the read of an unsigned integer from indeterminate bytes, under `allowUndefUIntRead`.
- With any configuration: untyped byte reinterpretation (no effective types, as under `-fno-strict-aliasing`) and two's-complement arithmetic signed right-shift (`>>`).

### C. Open Model Discrepancies

Open issues of the trusted model are kept in [ISSUES.md §3](ISSUES.md#3-the-trusted-model). Those that bear on this policy:

- **Zero-length libc calls with a null pointer are not modeled.** The policy above does not patch `memcpy`/`memmove`/`memset`/`memcmp` calls with `n == 0`, and the contract predicates `OptReadable` and `OptWritable` admit `NULL` with length 0. The rules of [`Libc.ExtOk`](../lean/framework/Machine/Libc.lean) for these four functions take pointers into live blocks only, so `Libc.ExtStep` gives `.ub` for `memcpy(NULL, NULL, 0)` (ISSUES.md, M14).
- **Data-race freedom is defined and not yet claimed by a project.** [`C99/Threads.lean`](../lean/framework/C99/Threads.lean) defines byte-granular access footprints (`AccessFootprint`, `stepFootprint`, `extFootprint`), the conflict predicate `ThreadPool.HasDataRace` and `ThreadPool.DRFSafe`. [`SepLogic/PCM/DRF.lean`](../lean/framework/SepLogic/PCM/DRF.lean) relates them to fractional ownership (`Heaplet.compat_covers_no_race`, `ThreadPool.pcm_cohort_drf_safe`, `pcm_shared_readonly_table_drf_safe`). libpsl's `Goal.concurrent_read_safety` is stated with `ThreadPool.Step` and block preservation, not with `ThreadPool.DRFSafe`.
- **Planned, not in the model:** exposed-block `int ↔ ptr` provenance, and bit-field writes into storage that is not initialised ([ROADMAP.md](ROADMAP.md#2-framework-features), feature 11).

---

## 5. Public Specification Quality & Wide Precondition Templates

The Lean kernel guarantees that every proof satisfies its stated contract, not that the stated contract is wide enough for real C callers or covers every exported ELF symbol. To prevent overly narrow, implementation-leaking, or vacuous public specifications:

1. **Standard Wide Precondition Templates (Hostile-Input Default):** Public contracts for new libraries should be built from composable byte-granular templates over [`SepLogic.PCM`](../lean/framework/SepLogic/PCM.lean) (allowing arbitrary pointer offsets, embedded structs, disjoint slices within one allocation, `NULL` with `len = 0`, and universally quantified `∀` scalar integers): `PureScalar`, `ReadBuf`, `WriteBuf`, `InOutBuf`, `CStrSlice`/`OptCStrSlice`, `OutCell`/`OptOutCell`, and the `(block, offset)`-keyed handle predicates `EmbeddedHandle`/`HandleAt`/`OptHandleAt`, all defined in [`SepLogic/PCM/ApiTemplate.lean`](../lean/framework/SepLogic/PCM/ApiTemplate.lean).
2. **Spec-Smell Markers (`M1`–`M8`) Flagged for Review** (the linter is [`SepLogic/SpecAudit.lean`](../lean/framework/SepLogic/SpecAudit.lean), whose `SmellCode.label` gives the names below; no gate runs it on the projects' contracts):
   - **M1 (`M1_INTERNAL_STATE_LEAK`):** Public `requires` dereferencing opaque internal fields (`strm->state->status`, `st->gzindex`, `st->sym_next`).
   - **M2 (`M2_MAGIC_CONST_IN_PRE`):** Hardcoded internal state codes or undocumented numeric limits inside public `requires`.
   - **M3 (`M3_WHOLE_BLOCK_OR_ZERO_OFFSET`):** Whole-block `PtrDisjoint`/`block(a) != block(b)` or hardcoded offset-0 (`.ptr b 0`) where byte-range `SeparatedSlices` / `PointsToRaw` applies (rejects embedded structs and sub-slices).
   - **M4 (`M4_MISSING_NULL_WHEN_ZERO_LEN`):** Requiring non-null pointers when `len = 0` or on arguments explicitly null-checked by the C body.
   - **M5 (`M5_HIGH_PRECOND_COMPLEXITY`):** Public `requires` with five or more boolean connectives, an implication, or three or more quantifiers, counted after unfolding helper predicates.
   - **M6 (`M6_SCALAR_DOMAIN_RESTRICTION`):** Restricting plain integer inputs without an explicit upstream header citation (instead of proving safe error return on out-of-range inputs).
   - **M7 (`M7_UNAUDITED_EXTRA_PRECOND`):** Custom precondition predicates outside the standard template vocabulary lacking an explicit header-documentation citation.
   - **M8 (`M8_WEAK_PTR_POSTCOND`):** Pointer-returning public APIs whose postcondition only proves type well-formedness (`RetCanon`) instead of a usable caller guarantee (one of the predicates in `ptrValidityPreds`, such as `CStrSlice`, `HandleAt` or `PointsToRaw`).
3. **Export Accounting:** Every global exported ELF symbol in a library's static archive should either carry a verified public contract or appear in the exclusion manifest [`tools/symbol_exclusions.json`](../tools/symbol_exclusions.json) with a rationale (such as zlib's 9 undocumented exports listed in Section 1). `make check-symbols` compares the two.

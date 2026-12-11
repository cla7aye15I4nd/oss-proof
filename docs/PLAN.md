# Targets, Current State & Roadmap

This is the **single source of truth** for what `oss-proof` is aiming at, where every piece stands today, and what happens next.
- Rules & UB definitions: [UB-STANDARD.md](UB-STANDARD.md)
- Semantics & TCB architecture: [SEMANTICS.md](SEMANTICS.md)
- Agent & coding discipline: [AGENTS.md](../AGENTS.md)

---

## 1. Mission & End Targets

**Mission.** One fixed, executable C2y semantics in Lean 4, and on top of it:
1. a **whole-program memory-safety theorem** (`Spec.ContractSafety` on `main(argc, argv)`) for the `curl` command-line tool; and
2. real, Release-mode ASan/UBSan/LSan-reproducible memory-safety bugs in `curl` and its dependencies (upstream patches under `env/patches/`).

**Decisions in force (2026-12-09).**

| Decision | Consequence |
|---|---|
| **`curl` is the first and only proof target** | no stepping-stone program; every engine feature is justified by a curl function that needs it |
| curl is proved in **upstream's default resolver configuration (threads)** | the non-threaded resolver installs a `SIGALRM` handler that calls `siglongjmp` on every serial transfer, which is undefined behaviour; so the semantics gains threads, and a data race is undefined behaviour |
| The program logic is rebuilt on **Iris** (Lean 4 port, `iris-lean`); existing proofs are not a constraint | the spike of Phase 0 passed on reaching the trusted statement; proof cost is still open; fallback in §6 |
| Kernel TCB cap is **5,000 LOC**; gaps are closed by modelling, not by assumption | signals are modelled (S1); the rows of §4 are work items, not caveats |
| What runs is what is proved; `env/Dockerfile` is the differential-test reference only | unchanged |
| **Strict Proof-LoC budget: 1:1–1:2 proof:C LoC** | if any proof exceeds 2× C LoC, stop writing proof boilerplate and strengthen `proof/Logic/WP/*` + `proof/Logic/Auto.lean` |

**Proof object: curl-core.** The pinned static musl build of [`env/Dockerfile`](../env/Dockerfile) — HTTP/1 only (`http`, `https`, `file`); mbedTLS, zlib, libpsl; no assembly, no SIMD intrinsics; upstream's default threaded resolver; curl and the three libraries at their upstream head commits of 2026-12-09, musl at its head. Checked on the binary (2026-12-09): it reports `AsynchDNS`, creates resolver threads on a name lookup, installs no `SIGALRM` handler, and links neither `siglongjmp` nor `sigsetjmp`; the only disposition seen is `SIGPIPE` → `SIG_IGN` (the passphrase-prompt handler of the earlier OpenSSL build is gone); `cpuid`, AES-NI and SSSE3 instructions are absent from the binary.

| ID | Target | Done When |
|---|---|---|
| **T1** | **Sound, fixed C2y semantics with threads** | no open row in §4; Kernel TCB ≤ 5,000 LOC |
| **T2** | **Iris-based program logic** | a rule for every IR construct curl uses, sequential and concurrent; adequacy into `Spec.ContractSafety` with standard axioms only; old logic removed |
| **T3** | **Run = prove** | curl-core and its libraries run on `Semantics.step` + `Libc.call` and agree with the native reference binary on curl's test suite |
| **T4a** | **curl theorem** | `Curl.safety` (`proof/Curl/Contract.lean`): `main` is safe for every input, environment, signal timing and thread schedule; the only assumptions are the specifications of the library functions curl calls (69 today) |
| **T4b** | **Whole program** | those specifications are proved; zero function-level assumptions |
| **T5** | **Audit tier** | curl with all protocols keeps running in CI; candidates found by proofs, hazard scans or sanitizer builds are reported only under [AGENTS.md](../AGENTS.md) §5 |

---

## 2. Current State Snapshot (2026-12-11)

| Area | Status | Verified Facts |
|---|---|---|
| **Kernel TCB** | Green | **2,072 / 5,000 LOC** (`tcb/Core` + `tcb/Semantics` + `tcb/Spec`, incl. `Eval.ErrnoInitOk`); asynchronous signal delivery modelled; single-threaded |
| **Compiler & Libc TCB** | Green | `tcb/c2lean/*.rs` **9,532 LOC** (audited 2026-12-10, Phase 1 step 4); `tcb/Libc*.lean` **2,503 LOC**; 236 compiled musl TUs in `Musl.All` and 3 in the glibc bridge `Musl.Glibc` (linked only for programs translated against glibc headers); `projects/musl/*.c` (1,881 lines of hand-written replacements) is trusted in practice, see E2 |
| **Gate** | Green | `lake build` (`CoreLoader`, `Curl`), `lake test` (Rust 84/84, Litmus 80/80, `tests/` 99/99, `check-arch`, `check-tcb`), `lake exe cproof status`, corpus 1,447 passed / 0 mismatches / 0 missed UB (2026-12-11) |
| **curl's test suite on curl-core** | 893 pass on the whole suite with the 16 known gaps excluded, locally after the translator audit and in CI (2026-12-10); before the audit, on tests 1 to 3500: 879 / 894 | the model runs the image's translation of curl (236 TUs) with mbedTLS (116), zlib (15), libpsl (2) and `Musl.All`, no glibc bridge; the native reference passes 893 of the same 894 tests (host without stunnel). The 16 are the work list of Phase 4 |
| **curl's test suite on curl-full** (audit tier, T5) | CI: 16 `curl-cli-diff` shards | upstream head, glibc-header translation, linked with `Musl.Glibc` + `Musl.All` |
| **Iris-based logic & `Curl` proofs** | Active sole proof engine (2026-12-11) | `iris-lean` `0e7603a8`, `batteries` `b4b25a38`, `Qq` `ff055a2f` pinned in `lake-manifest.json`; `proof/Logic/{Notation,Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` **17,125 LOC** (**2,346 declarations**, standard axioms only); address-taken locals (`fnHolds_intro_taken`, `wpA_scope_taken`), `goto` (`wpA_goto` / `wpA_label`), `errno` (`CGS.errnoBlk`, `errnoPt`), persistent `blkInfo` (`c99BlkSizeGe`, `c99BlockAligned`), read-only `MemByte` global tables (`roMemTable`, fn-ptr tables), direct `Libc` specs (`__errno_location`, `fcntl`, `select`, `strncmp`, `strcspn`, `clock_gettime`, `calloc`, `memcmp`, `rand`, `srand`), generic pointer-array / chain-zipper combinators (`ptrElemArray`, `linkedChain`, `ptrAnchorZip`), and pure-MetaM env lookup / auto-framing `wp_call` / `collectAssignedVarsMeta?` added. **22 TUs / 146 functions** proved on Iris (`proof/Curl/IrisProof/`, **6,948 LOC**, **2,496 declarations**, standard axioms only): `ToolStderr` (53 LOC, 1 fn), `Strcopy` (93 LOC, 1 fn), `Timediff` (124 LOC, 2 fns), `ToolMain` (281 LOC, 2 fns), `Dynbuf` (all 12 non-variadic fns in 646 LOC), `Warnless` (18 fns, 187 vs 242 C LoC, 0.77:1), `Strdup` (4 curl fns + musl `explicit_bzero`, 243 vs 134 C LoC, 1.81:1), `Bufref` (7 fns, 294 vs 149 C LoC, 1.97:1), `Strcase` (6 fns, 260 vs 133 C LoC, 1.95:1), `Llist` (12 fns, 553 vs 280 C LoC, 1.98:1), `Nonblock` (1 fn, 78 vs 92 C LoC, 0.85:1), `Wait` (1 fn, 96 vs 93 C LoC, 1.03:1), `Strequal` (5 fns, 188 vs 95 C LoC, 1.98:1), `Slist` (5 fns, 277 vs 140 C LoC, 1.98:1), `Strparse` (`Strparse/Num.lean` 345 + `Strparse.lean` 329 = 674 vs 339 C LoC, 22 fns, 1.99:1), `MuslTime` (3 musl TUs/fns: `gettimeofday`, `__secs_to_tm`, `gmtime_r`, 395 LOC), `Timeval` (9 fns, 545 vs 278 C LoC, 1.96:1), `Splay` (`Splay/Tree.lean` 447 + `Splay.lean` 267 = 714 vs 396 C LoC, 11 fns, 1.80:1), `Hash` (`Hash/Core.lean` 527 + `Hash.lean` 498 = 1,025 vs 513 C LoC, 23 fns, 1.998:1), and `Curl.safety` in `proof/Curl/Contract.lean` (66 LOC, 4 assumed `main` callees) + generic non-vacuity in `proof/Curl/NonVacuity.lean`. Open in logic: varargs, `exit`, bit-fields, threads |
| **curl-core reference build** | Builds, translates, exports its test tree | curl `b3ade9c1` (8.24.1-DEV), mbedTLS `ae4c2b25` (4.3.0, development head), zlib `358aaf67`, libpsl `06ea770d`, musl `7813e91`, all pinned by commit; HTTP/1 only; threaded resolver on; translated in the image with 0 errors: curl 236 / 236, mbedTLS with TF-PSA-Crypto 116 / 116, zlib 15 / 15, libpsl 2 / 2 TUs; the image also builds curl's test servers and exports `runtests.pl` with them |

**Measured size of the proof** (2026-12-10, on the image `build/curl-core-musl`: the Core-IR under `ir/curl-core`, `bin/curl` and `curl.map`; counted by scratch scripts kept outside the repository, the binary figures also with `readelf`. A statement is a Core-IR statement other than `seq`, `skip`, `scope`. "Deduplicated" merges the 7 header inline functions that 28 units each carry a copy of; "reachable" is the closure from `main` over direct calls, functions whose address is taken, and functions in the initialisers of reachable objects).

| Quantity | Value |
|---|---|
| curl functions | 2,506 definitions (1,389 `static`, 1,117 external) in 236 units, 158 of which are linked; 2,485 deduplicated; **2,258 reachable from `main`** |
| curl statements | 110,654; 110,547 deduplicated; **103,607 reachable** |
| real loops | 790 loops in 580 functions (720 reachable); a further 1,919 `whileLoop` nodes are `do { … } while (0)` |
| functions in the static binary | 2,809 ELF function symbols (curl 1,415 · mbedTLS 967 · musl 387 at 309 addresses, 78 being weak aliases · zlib 18 · libpsl 17 · toolchain 5); the earlier OpenSSL build of the same curl had 12,280, of which OpenSSL 10,325 |
| library interface used by curl | 69 functions (mbedTLS 57 · zlib 6 · libpsl 6) and one object, `mbedtls_x509_crt_profile_next` |
| call graph (direct calls) | of the 2,485: 1,526 functions in 11 acyclic layers (658 leaves; 658, 289, 182, 186, 110, 52, 25, 11, 9, 3, 1) · 44 on call cycles (34 in 8 groups, the largest of 13 around `Curl_close`, `multi_done`, `curl_multi_cleanup`; 10 call only themselves) · 915 above a cycle. Of the 2,258 reachable: 1,374 in 11 layers (581 leaves) · 39 on cycles · 845 above |
| function tables (dynamic dispatch) | 423 entries in 52 objects, naming 227 functions; 949 indirect call sites in 539 functions, 678 of them allocator callbacks (reachable: 868 and 618) |
| resolver thread code | 65 functions, 1,996 statements: `asyn-thrdd.c` 24 / 1,017 · `thrdpool.c` 15 / 501 · `thrdqueue.c` 17 / 380 · `curl_threads.c` 9 / 98; 63 reachable; ≈ 25 run on worker threads (read from the source, not measured) |
| proof cost today | `Curl/IrisProof/Dynbuf.lean`: **~260 proof lines** (646 LOC total with specs) for all 12 non-variadic `dynbuf` functions (down from 2,121 lines in legacy `DynbufAuto.lean`); Wave 1 (`Warnless`–`Llist`, 48 fns): **1,537 Proof LoC vs 938 C LoC (1.64:1)**; Wave 2 (`Nonblock`, `Wait`, `Strequal`, `Slist`, `Strparse`, 34 fns): **1,313 Proof LoC vs 759 C LoC (1.73:1)**; Wave 3 (`Timeval`, `Splay`, `Hash`, 43 curl fns): **2,284 Proof LoC vs 1,187 C LoC (1.92:1)** (+ `MuslTime` 395 LOC for 3 musl TUs); all 22 proved TUs / 146 functions: **6,948 LOC total** |

**C constructs curl uses that have no rule today** (functions: all definitions / deduplicated / reachable): bit-fields 732 / 720 / 685 · varargs 34 / 34 / 31 · call cycles 44 / 44 / 39 · threads, mutexes, condition variables, atomics (15 `__c11_atomic_*` call sites). *(Address-taken locals — 631 reachable fns, `continue` — 72 reachable fns, `goto` — 184 reachable fns, and read-only function-pointer table dispatch via `roMemTable` + `CallableFn` now have rules in `proof/Logic/` as of 2026-12-11.)*

**How curl's threads behave** (read from the 8.23.1-DEV tree; to be re-read at the pin): only the main thread creates threads (at most 2 per easy handle's multi, 20 per real multi); shared state sits behind two mutexes (pool, queue); three lock-free reads touch fields that never change after publication; work items move between threads by list insertion and removal under a lock; release `curl` sets quick-exit, **detaches** its resolver threads and never joins them, so `main` can return while a worker is inside `getaddrinfo`. No data race was found in that code.

---

## 3. Architecture on Iris

The trusted statement does not change in kind: the final theorem is `Spec.ContractSafety … Libc.call` over our own semantics. Iris lives entirely in the untrusted layer and is checked by the Lean kernel.

| Layer | Content | Trusted |
|---|---|---|
| `tcb/{Core,Semantics,Spec,Libc}` | IR, `step`, thread pool, theorem statement, libc/syscall/pthread model | **yes** |
| `proof/Logic/Lang` | the semantics as an Iris thread-pool language: a thread is (statement, frame stack, per-thread state); a primitive step is `∃ oracle, step …`; undefined behaviour is stuckness; `pthread_create` forks | no |
| `proof/Logic/Heap` | resource algebra for C memory: byte-level points-to with fractions, block tokens (heap / stack / global, size) for `free`, persistent read-only facts; typed, field, bit-field and array points-to derived from bytes; state interpretation tying it to `Mem` | no |
| `proof/Logic/WP` | weakest precondition for IR statements with one postcondition per exit (normal, `break`, `continue`, `return`, `goto` label); loops, recursion and backward `goto` by Löb induction; function specifications as persistent propositions, so direct, indirect and table calls use one rule | no |
| `proof/Logic/Conc` | lock invariants for mutexes, condition variables, thread creation / join / detach with ownership transfer, exclusive-owner rules for atomics, invariants for signal-handler flags | no |
| `proof/Logic/Libc` | specifications of the `Libc.call` externals | no |
| `proof/Logic/Adequacy` | a proved `wp` of `main` ⟹ `Spec.ContractSafety`, through Iris's thread-pool adequacy | no |
| `proof/Logic/Auto` | MetaM automation on the Iris proof mode: symbolic execution, call rule with frame inference, registered struct invariants, loop-invariant library, segment-wise proving of big functions | no |
| `proof/Curl/{Code,Math,IrisProof,Contract,NonVacuity}` | generated code & public contract, mathematical models, Iris proofs, front-door theorem & non-vacuity | no |

What Iris supplies and we stop building ourselves: the separation-logic proof mode (no heap variables in proofs), ghost state and invariants, fractional ownership, higher-order specifications (curl's 423 table entries, callbacks with `void *` user data), Löb induction, thread-pool adequacy.

What Iris does not supply: C semantics, a memory resource for our block/byte model, C-specific rules, automation.

Known mismatch: Iris is affine, so a proof does not show absence of leaks. The theorem claims absence of undefined behaviour; leak-freedom stays a testing concern (LSan) until a linear discipline is added.

Policy changes this required (done 2026-12-10 with the first Iris code): pinned Lean dependencies `iris-lean`, `batteries`, `Qq` in `lakefile.toml` and `lake-manifest.json` (AGENTS.md §1); the `check-arch` barrier table of AGENTS.md §2 has a row for the new layer and forbids the packages in every trusted layer, in compiled C and in the old logic; `check-tcb` walks the whole dependency closure (including the packages, constructors, recursors and opaque bodies) and reports the new layer's adequacy theorem beside the project theorems.

While both logics exist, the new layer sits beside the old one under the same Lake library `Logic` and reuses the old heap model (`Logic.Soundness.Heaplet`, `Heaplet.Holds`) as its resource algebra, so every memory fact already proved against `Semantics.step` is reused, not re-proved.

---

## 4. Soundness Ledger: What Is Trusted, What Is Checked

| Link | Trusted or checked | Evidence / gate |
|---|---|---|
| C source → Core-IR (`tcb/c2lean`) | **trusted** | differential tests vs Clang `-O0` ASan/UBSan and `-O2`; audited construct by construct on 2026-12-10 (Phase 1 step 4): 84 unit tests, 18 new programs in `tests/`; what is rejected and what is accepted without modelling is listed in [UB-STANDARD.md](UB-STANDARD.md) §4 |
| Core-IR → `.olean` (`CoreLoader`) | kernel-checked | one definition per unit |
| what runs = what is proved | **by construction for all checked-in `curl-core` units** (linking gap E8 still open) | executor (`diff-curl --module Curl.Code.All`) and proofs (`Curl.IrisProof`) now import the **exact same checked-in `curl-core` `.olean`s** under `proof/Curl/Code/All/` (236 TUs), plus `proof/Mbedtls/` (116), `proof/Zlib/` (15), `proof/Libpsl/` (2), and `proof/Musl/All/` (236); all 22 proved units (18 `curl-core`: `Src__tool_main`, `Src__tool_stderr`, `Lib__curlx__timediff`, `Lib__curlx__strcopy`, `Lib__curlx__dynbuf`, `Lib__curlx__warnless`, `Lib__curlx__strdup`, `Lib__bufref`, `Lib__strcase`, `Lib__llist`, `Lib__curlx__nonblock`, `Lib__curlx__wait`, `Lib__strequal`, `Lib__slist`, `Lib__curlx__strparse`, `Lib__curlx__timeval`, `Lib__splay`, `Lib__hash` + 4 `musl`: `Src__string__explicit_bzero`, `Projects__musl__posix_sys_wrappers`, `Src__time____secs_to_tm`, `Src__time__gmtime_r`) verified directly against the musl `curl-core` translation on 2026-12-11 |
| `Semantics.step` | **trusted** | UB-STANDARD rows with tests; corpus: 0 missed UB |
| `Libc.call` | **trusted** | differential tests; audited 2026-12-09 (row E6) |
| libc user-space code | not trusted, except E2 | compiled musl C |
| program logic, project proofs | not trusted | kernel-checked; axiom report in `lake test` |

**Audit of 2026-12-09.** No `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `@[extern]` in `Core`, `Semantics`, `Spec`, `Libc`, `Logic`, project proofs. `partial def` only in meta code.

**Rows.** A row is open while a real execution can do something no oracle makes the model do.

| ID | Gap | Status |
|---|---|---|
| **S1** | Signals: a handler may run before any step; inside a handler only its own storage and `abort`/`_Exit`/`_exit`/`write` are defined; `longjmp` is UB; unmodelled `sa_flags` are UB; fresh-process premise in `Spec` | **closed 2026-12-09**; stricter than ISO C until E7 |
| **S5** | **Threads.** `pthread_create` fails in the model; real curl creates resolver threads | open — Phase 1 |
| **E1** | **Process exit.** The theorem ends when `main` returns; the real process then runs `exit()` (atexit handlers, destructors, stdio flush) while detached threads may still run. The test harness re-enters `exit` and discards UB found there | open |
| **E2** | **Hand-written libc replacements** `projects/musl/*.c` behave more benignly than musl (`putenv` copies, `getpwuid`/`gethostbyname` statics never freed, locale fixed to "C", time zone fixed to UTC, `iconv`, `atexit` capacity; `pthread_self`, thread-specific data, `pthread_once`, locks and atomics are single-thread stubs) and are counted as 0 TCB | open |
| **E3** | `constructor`, `destructor`, `cleanup` attributes were dropped by `c2lean` | **closed 2026-12-10**: rejected with a translation error, like every attribute outside the accepted list. None occurs in the compiled sources: curl 236, mbedTLS 116, zlib 15, libpsl 2 and musl 236 units translate with 0 errors. Translating them faithfully would need a start-up and exit sequence in the theorem (row E1) |
| **E4** | A `va_list` stays usable after its variadic function returns | open |
| **E5** | A backward `goto` past a declaration without initialiser kept the old value (C17 6.2.4p6 makes it indeterminate; confirmed by test: the model printed 5, as compilers do) | **closed 2026-12-10** in `c2lean` (UB-STANDARD FN-8, tests `90`, `ub_29`); changes 2 functions of mbedTLS and none of curl, zlib, libpsl or musl |
| **E6** | `Libc.call`: unmodelled `syscall()` numbers return `ENOSYS` instead of UB; `setenv`/`unsetenv` keep stale pointers valid; `write` to fd 1/2 is never short; `mmap`/`munmap`/`mprotect` ignore flags and partial ranges; `recvmsg` writes no control data; `getcwd(NULL, n)` follows glibc; `errno` not set on some failures; result ranges narrower than Linux (`sysconf`, `getaddrinfo` length, `readdir` fields) | open, 19 items |
| **E7** | `volatile` is dropped by `c2lean`; needed for the `sig_atomic_t` exception of S1. Objects declared `volatile` in the compiled sources (2026-12-10): curl 0, zlib 0, libpsl 0; mbedTLS 2 (`mbedtls_ct_zero`, `tf-psa-crypto/utilities/constant_time.c:29`; `memset_func`, `tf-psa-crypto/platform/platform_util.c:75`); musl 6 objects (`lock` in `src/prng/random.c:26`, `ofl_lock` in `src/stdio/ofl.c:6`, `dummy` in `src/stdio/fflush.c:4`, `__stdin_used`, `__stdout_used`, `__stderr_used` in `src/stdio/std{in,out,err}.c`) and 4 locals `y` in `src/internal/libm.h` (lines 133, 157, 166, 175). None is a flag written by a signal handler | open |
| **S2** | Model libc vs binary libc: start-up, syscall wrappers, allocator, stdio internals, thread primitives are modelled, not translated | open; a gate lists every musl object of the reference binary as compiled, modelled, or boundary |
| **S4** | `relaxed` rows of UB-STANDARD (misaligned pointer formation, strict aliasing, unsequenced side effects, `restrict`) | accepted, stated with the theorem |
| **S6** | Assembly is not translated | accepted; curl-core is built without assembly, musl's assembly objects are modelled. One exception: an `asm` statement with an empty template and no output operand is translated as a no-op (mbedTLS's `mbedtls_platform_zeroize` optimisation barrier) |
| **E8** | **Linking.** The theorems are stated over `Core.linkTUs`; the executor links with `CoreLoader.Macro.linkTUArray` after `LibArchive.resolveForTUs`. They differ in five ways. (1) *Units*: `linkTUs` links the list it is given; the executor adds the archive units that define a symbol the program leaves undefined, transitively (and `__stdio_exit` once a stdio unit is picked), and drops the program's own `_IO_FILE` record when musl's is linked. (2) *Records*: `linkTUs` keeps the first record per tag for the whole program; the executor keeps a unit's record under a name of its own (`tag@index.unit`) when it differs from the one linked first, and rewrites that unit. (3) *`static` symbols* are named `(tuId, name)` with `tuId` the base name of the file: under `linkTUs` two units with the same base name share one name space (the first function wins, both objects stay in `globals`); the executor gives the later unit the name `tuId@index` (since 2026-12-10, litmus `Link_same_file_name_statics_stay_local`). (4) *Objects*: `linkTUs` concatenates the `globals` of all units; the executor keeps one definition per symbol, the first, replaced by a later one that has an initialiser when the first has none. (5) *Functions*: both resolve a symbol to its first definition; `linkTUs` keeps the later ones in `fns` as well. To agree with the executor, `linkTUs` has to do (2), (3) and (4) and be applied to the list `resolveForTUs` returns. **On curl-core today** (605 units: curl 236, mbedTLS 116, zlib 15, libpsl 2, musl 236; measured 2026-12-10): (2) 20 tags are completed differently in different units (`psa_global_data_t` is 568 bytes in one file and 368 in another; `MBEDTLS_PRIVATE` member names; musl's public `struct _IO_FILE`), so the same units linked by `linkTUs` are a different program; (3) 12 base names occur twice (`base64.c`, `md5.c`, `sha256.c`, `version.c`, `psl.c`, `basename.c`, `inet_ntop.c`, `inet_pton.c`, `rand.c`, `snprintf.c`, `strdup.c`, `strerror.c`) and no two of those units define the same `static` name; (4), (5) no object or function with external linkage is defined in more than one unit | open for (1), (2), (4): they need a change of `Core.linkTUs` (kernel); (3) closed in the executor 2026-12-10 |
| **E9** | **Integer to pointer.** mbedTLS masks pointers through `uintptr_t` (Spectre v1 countermeasure, on by default); rule PTR-18 makes the conversion back undefined, so every TLS handshake stops there | open — decide between modelling the conversion and building the reference with `-DMBEDTLS_SPECTRE_V1_COUNTERMEASURES=0` (the model then completes a TLS 1.3 handshake) |
| **E10** | **Contracts the translator accepts and the model does not check** (found by the audit of 2026-12-10; the full list is UB-STANDARD §4): a `_Noreturn` function that returns (C17 6.7.4p8; UBSan reports it, the model continues); the GNU attributes `nonnull`, `returns_nonnull`, `malloc`, `alloc_size`, `alloc_align`, `assume_aligned`, `const`, `pure`, which a compiler may rely on; a struct assignment between partially overlapping objects (6.5.16.1p3; ASan reports it, the model copies with `memmove`); `_Atomic` and `_Thread_local` objects are ordinary objects (exact with one thread, to be revisited with S5); an assembler label on a declaration is ignored; the bound of an array parameter is not evaluated where Clang does not issue `-Wvla` (a function defined in a system header, or under a diagnostic pragma; UB-STANDARD §4) | open |

---

## 5. Roadmap

Each step is one change that keeps the gate green; one build at a time ([AGENTS.md](../AGENTS.md) §4).

### Phase 0 — Iris spike *(done 2026-12-09; adopt)*
A standalone Lake project outside the tracked tree, depending on `iris-lean` `0e7603a8` (toolchain v4.36.0, plus `batteries` and `Qq`) and on this repository. 1,849 lines, 0 `sorry`, 0 `axiom`.

| Question | Result |
|---|---|
| Is the library usable? | program logic with fork and adequacy, resource algebras (exclusive, fractional, agreement, authoritative, heap), invariants, later credits, proof mode, HeapLang with lock libraries are present; 0 `sorry`, 0 `axiom` in the library; builds from source in 119 s, peak 2.1 GB |
| Can Iris stay entirely below the trusted statement? | **yes**: `Spec.ContractCallSafe` for a small C function was derived through Iris's `wp_adequacy_gen` with the three standard axioms only; the existing heap model (`HeapPCM`, `MemSound`) is reused underneath as a resource algebra |
| Do the core rules go through? | sequence, assignment, `if`, `while` by Löb induction with `break`/`continue`/`return`, load and store (globals and struct fields) are proved. **Not built:** internal call/return, external calls, `goto` |
| Proof size and speed | `curlx_dyn_len`: 15 lines (today 15); `curlx_dyn_init`: 63 lines by hand (today 19 with `wp_auto`); elaboration 2–4× faster than today; peak memory 1.9–2.1 GB, of which about 1.9 GB is import loading. The "no longer than today" criterion is therefore **not decided**: it needs the symbolic executor of Phase 3 |
| Large proof states | framing 80 hypotheses 0.18 s; destructuring 80 hypotheses at once 1.5 s (quadratic) |
| Threads | fork, per-thread state in the thread's expression and stuttering steps for blocking calls fit; a pool-level race rule does not fit Iris's per-thread step (see §6) |

Findings that shape Phase 2: `Semantics.step` keeps the continuation in the frame, so Iris's bind rule is unusable and the weakest precondition is continuation-passing with one postcondition per exit; returning a stack frame needs a frame-token resource; contract postconditions that mention memory need the strong form of adequacy; 45 of 52 lemmas in today's `Adequacy.lean` are private and must be exported or re-proved.

### Phase 1 — The model: threads and the open rows → T1 *(independent of the logic; starts now)*
1. **Entry and exit** (E1, E3): the theorem covers `exit(main(…))`; constructors and destructors are translated or rejected.
2. **Threads** (S5): a pool layer over the unchanged `step` — per-thread stack depth, `errno` and active-signal list; scheduling through the oracle; **data race = undefined behaviour**; `pthread_create/join/detach/self`, mutexes, condition variables, `pthread_once`, thread-specific data modelled in `Libc` (musl's own thread code is not compiled: it is racy under strict C11); process end with live detached threads. Design estimate: kernel ≈ +190 LOC, Libc ≈ +460 LOC. The single executor iterates the pool step. Litmus and `tests/` thread tests against a TSan reference build.
3. **Remaining rows**: E4, the `syscall()` row of E6, E7 with the `sig_atomic_t` exception, E5, E2 (count the wrappers as a TCB tier, then replace each by real musl or route it through the oracle), the other E6 rows.
4. **Audit of `c2lean`** *(done 2026-12-10)*: the lowering of every construct against the semantics, with a regression test per finding.
   - *Wrong results, fixed:* constant expressions folded without their C types (`(unsigned char)300`, `-1 < 1u`, `1 << 31`, …; test `81`); an array member initialised by a list with implicit zero elements was all zero, at file and block scope (`82`; in curl-core this emptied the ALPN lists `ALPN_SPEC_H11` and `ALPN_SPEC_H10_H11` of `lib/vtls/vtls.c`, in musl `__c_dot_utf8_locale`); enumerations wider than `int`, with negative values, or `packed` (`83`); floating constants out of range read as 0 (`84`); a static initialiser for an anonymous struct inside an anonymous union (`87`); two block-local labels of one name (`86`); locals of one name in two statement expressions shared one object, and a local could collide with a generated temporary (`89`); a local whose address is needed only by an lvalue the lowering meets late (`_Generic`) was a register before that point and a stack object after it (`91`); `offsetof` uses from one macro position paired in the wrong order inside an initialiser; row E5 (`90`, `ub_29`).
   - *Reports of undefined behaviour that C does not make, fixed:* a scalar hidden by an aggregate of the same name in an inner block (`85`); `extern int e = 5;` (`88`).
   - *Now rejected instead of dropped or guessed:* the list in UB-STANDARD §4. In the compiled sources nothing is rejected (curl 236 / 236, mbedTLS 116 / 116, zlib 15 / 15, libpsl 2 / 2, musl 236 / 236 units); in the external corpus 22 programs are (7 over-aligned objects, 1 GNU cast to a union, 1 block-scope redefinition of a tag, 9 builtins without a rule, 3 static initialisers of a flexible array member, 1 variable length array parameter; 8 of them agreed with Clang before).
   - *Follow-up of 2026-12-10* (the items the audit had left open in the translator). *Wrong results, fixed:* `__builtin_constant_p` evaluated its operand and answered through the oracle (test `93`); the bound of an array parameter was dropped with its side effects and its undefined behaviour when not positive, because Clang's AST dump shows `int a[n++]` as `int *a` (`gcc-torture/pr77767` aborted on the model once `__builtin_abort` had a rule): every variable length array is now a translation error. *Reports of undefined behaviour that C does not make, fixed:* a `goto`, or a `switch` with a `case` label, into the body of a `for` or `do` loop that contains `continue` (`92`); library builtins (`__builtin_strlen`, `__builtin_abort`, …) are calls of the library functions (`94`); `__builtin_assume` and `__builtin_ia32_pause`, which mbedTLS (2 sites) and curl (1 site) call, are lowered (`96`, `ub_30`); a statement expression may end in a labelled expression (`95`). *Rejected:* a static initialiser for a flexible array member; a builtin without a rule. *Harness:* a program of `tests/` that the translator rejects now fails `lake test` (it was skipped). Churn in generated code: 4 of the image's 369 units (`lib/easy.c`, `lib/vdns/dnscache.c`, mbedTLS `cmac.c`, zlib `inffast.c`), 1 of musl's 236 (`src/stdio/vfscanf.c`), none of the five checked-in curl units; curl tests 1 to 300 on the regenerated image: 173 pass, 0 fail.
   - *Not fixed; the model is the stricter side:* access to a member of a `packed` record at an offset below the alignment of its type is UB at the store; C11 atomics on types other than 32-bit integers. Neither is the cause of a failing test of curl's suite on curl-core (Phase 4).
   - *Not fixed; the model is the more permissive side:* row E10.

Every fix lands with its UB-STANDARD row and tests.

### Phase 2 — Logic core on Iris → T2
1. `Logic/Lang`, `Logic/Heap`, `Logic/WP`: multi-exit weakest precondition; rules for every statement and expression form of the IR, including bit-fields on the storage unit, scopes with any number of address-taken locals, `switch`, `goto`, varargs; function specifications; `Logic/Libc`; `Logic/Adequacy`. *Done 2026-12-11:* the judgment `wpA` over an abstract environment; `CState prog` carrying `Eval.StaticInitOk` and `Eval.ErrnoInitOk`; persistent `blkInfo` (`c99BlkSizeGe`, `c99BlockAligned`); assignment, `if`, `while`, `switch`, `break`/`continue`, `goto`/`label`, `scope` with address-taken locals (`WP/Scope.lean`, `fnHolds_intro_taken`, `wpA_scope_taken`), load, store (fields, arrays, globals, `roMemTable` fn-ptr tables, `do {} while (0)` macros); function specifications as persistent propositions (`fnHolds`), one call rule for direct calls and calls through a pointer (`CallableFn`), return, recursion by Löb (`fnHolds_rec`); external calls (`wpA_call_ext`, `DirectExtValid`, `Logic.Libc`: `malloc`, `calloc`, `realloc`, `free`, `memcpy`, `memcmp`, `memset`, `strlen`, `strncmp`, `strcspn`, `__errno_location`, `clock_gettime`, `fcntl`, `select`, `open`, `signal`, `rand`, `srand`); adequacy with the final memory (`c_adequacy`, on `wp_strong_adequacy_gen`) and assembly `contractSafety_of_proved`. *Open:* varargs, `exit`, bit-fields.
2. `Logic/Conc`: the concurrent rules of §3.
3. Re-prove all `Curl` units on Iris and remove legacy proofs; update `check-arch`, AGENTS.md §2, SEMANTICS.md. *Done 2026-12-10:* all 5 `Curl` units / 18 functions (`ToolStderr`, `Strcopy`, `Timediff`, `ToolMain`, all 12 non-variadic `Dynbuf` functions) and `Curl.safety` (`proof/Curl/Contract.lean`) proved on Iris; `DemoCli`, legacy `Curl/Proof/`, and `Logic/Interface/{Refine,VCGen}.lean` removed; `Logic/Interface/Auto.lean` trimmed to `@[c_vc]` pure-eval lemmas; trusted code consolidated under `tcb/` and untrusted Lean code under `proof/`. *Open:* retiring the remaining shared heaplet/step-relation files under `proof/Logic/Soundness/` once Iris carries standalone soundness lemmas directly.

Steps 1 and 3 need only the sequential semantics and can run beside Phase 1.

### Phase 3 — Automation
Symbolic executor over the proof mode; call tactic with specification lookup and frame inference; registry of struct invariants with automatic fold/unfold; loop-invariant library (array scan, list walk, buffer append, C-string scan); automatic segmentation of large functions at labels and loop heads with per-segment diagnostics; shape-only specifications by default.
*Progress 2026-12-11:* `Logic/Auto.lean` (6,051 LOC) automates statement stepping, pure-MetaM `AbsEnv` lookup & `collectAssignedVarsMeta?`, expression/cast evaluation (`@[c_vc]` + `omega`), `do {} while (0)` macro unfolding, `goto`/`label`, string-literal & global loads/stores (`roMemTable` fn-ptr tables), struct field loads/stores (`fieldPt`), writable/read-only byte-slice bridges, pointer-array & chain-zipper combinators (`ptrElemArray`, `linkedChain`, `ptrAnchorZip`), address-taken stack slots, `malloc`/`calloc`/`realloc`/`free`/`memcpy`/`memcmp`/`memset`/`strlen`/`strncmp`/`strcspn`/`__errno_location`/`clock_gettime`/`fcntl`/`select`/`open`/`signal`/`rand`/`srand` external calls, and auto-framing direct/indirect function calls (`wp_call` / `wp_call_hyp`).
*Benchmarks:*
- **Met (2026-12-10):** all 12 non-variadic `dynbuf` functions proved in **~260 proof lines** (≤ 300 target; down from 2,121 lines in legacy `DynbufAuto.lean`), and all 5 checked-in `Curl` modules stay within the **1:1–1:2 proof-to-C LoC** rule.
- **Next:** the 581 reachable leaf functions of curl-core, recording the share that needs no hand-written proof. The mass proof of Phase 5 enforces the 1:1–1:2 proof-LoC budget on every module.

### Phase 4 — Run = prove → T3
Generate `Code/` from the reference image (musl headers) for curl and its three libraries; run curl's test suite on the semantics with a deterministic scheduler in the harness and compare with the native binary; CI switches its proof object to curl-core. Runs beside Phases 2–3.

*Done 2026-12-10:* the image translates curl, mbedTLS, zlib and libpsl and exports the IR, the native binary and curl's test tree; all **369** Lean modules (`proof/Curl/Code/All/` 236, `proof/Mbedtls/All/` 116, `proof/Zlib/All/` 15, `proof/Libpsl/All/` 2) are checked directly into `proof/` alongside `proof/Musl/All/` (236); all 5 proved `Curl` units now import `Curl.Code.All.*` directly so execution and proofs share identical `.olean` definitions; `curl-full` (glibc audit tier) is isolated into git-ignored `proof/CurlFull/`; CI has the jobs `curl-core-build` and `curl-core-diff` (8 shards). Commands and the result table are in [projects/curl/README.md](../projects/curl/README.md) §1.

*Work list* (tests of curl's suite the model does not pass: 15 of the 894 that run locally among tests 1 to 3500, and test 5029 found by the first CI run of the whole suite; the list CI excludes):

| Tests | Cause | Closed by |
|---|---|---|
| 20, 241, 1083, 1084, 1085 | name resolution runs in a second thread; since 2026-12-10 `diff-curl` ends such an invocation at its wall-clock limit (`--wall-secs`) and records the test as `timeout` | Phase 1 (S5); the harness then needs the deterministic scheduler |
| 61, 73, 977, 1136, 1476, 1629 | libpsl forms a pointer before the start of an array (C17 6.5.6p8); not visible to ASan/UBSan, so not reportable under AGENTS.md §5 | owner's decision: keep as a documented finding, or carry a patch in the reference build |
| 1696, 5029, and the 51 HTTPS tests once stunnel is installed | row E9 | owner's decision on E9 |
| 357, 3228 | more than 120 s on the model; both pass with `--fuel 20000000000 --timeout 900` (634 s together) | executor speed, or a CI step of their own with that limit |
| 1679 | fails on the native reference too | nothing to do in the model |

*Still open for T3:* row E8 (unifying `Core.linkTUs` with `linkTUArray`); `__builtin_assume` (mbedTLS `cmac.c`, 2 sites) and `__builtin_ia32_pause` (curl's spin lock, 1 site) are lowered by the translator since 2026-12-10 (UB-STANDARD §4).

### Phase 5 — curl's own code → T4a
Demand flows down from `main`, proofs flow up from the leaves. The work list is the list of function specifications `Curl.safety` still assumes beyond the library functions; progress is its length. Continuous assembly: after every module the final theorem is re-instantiated against the real linked program.
1. Layers 0–10 (1,374 reachable functions on no call cycle), `curlx/` first.
2. The 39 reachable functions on call cycles and the 845 above them (multi state machine, connection filters, protocol handlers), with the 423 table entries specified once per table.
3. The resolver threads: two lock invariants (pool, queue), the worker entry specification, the hand-off of work items, the detach path at exit.
4. `main`: the theorem for every input, environment, signal timing and schedule.
The compiled musl functions curl reaches are proved like curl's own code.

### Phase 6 — The libraries → T4b
Smallest first: libpsl (17 functions in the binary), zlib (18), then mbedTLS (967).

### Continuous — Audit tier (T5)
A proof that gets stuck, a hazard-scan hit or a sanitizer report is a candidate; it is reported only when it reproduces through the `curl` CLI under Release-mode ASan/UBSan/LSan and has a reachable trigger.

---

## 6. Risks and Fallbacks

| Risk | Signal | Response |
|---|---|---|
| `iris-lean` changes under us: 205 files changed between its last tag and the pinned commit, core algebra refactors landed on the pin day | every toolchain or pin bump | pin an exact commit; bump deliberately, one bump per change, with the gate; fallback is our own step-indexed model with the same rule statements |
| Proof mode slow on large C states | Phase 0: destructuring many hypotheses at once is quadratic (1.5 s for 80) | struct-level predicates; automation that introduces hypotheses one at a time; segment proofs |
| A pool-level race rule ("two threads have conflicting next accesses") cannot be stated in an Iris language, where stuckness is per thread | Phase 0 (read from the library) | the trusted rule stays the literal C11 5.1.2.4 definition; the Iris instance is an instrumented language with per-location reader/writer state, connected to the trusted rule by a simulation lemma in the untrusted layer. Unproven; decided in the design review of Phase 1 step 2 |
| Thread semantics slows the executor (CI shards run billions of steps) | Phase 1 step 2 measurement | the pool step is `step` plus two record updates while one thread exists |
| Automation effort underestimated; curl is 103,607 reachable statements | Phase 3 benchmarks | the mass proof waits for the benchmarks; no manual mass proving |
| mbedTLS is not the TLS library most curl installations use | by choice | stated with the theorem; the OpenSSL build stays in the audit tier (T5) |
| Affine logic lets leaks through | by design | LSan in differential tests; linear discipline as later work |

---

## 7. Explicit Non-Goals

- Functional correctness beyond what a public contract's `ensures` states.
- Weak-memory behaviour of atomics (non-`seq_cst` orders are treated as plain accesses, which is stricter than C11), or verifying Clang itself (see [UB-STANDARD.md](UB-STANDARD.md) §4).
- Any second interpreter, policy switches on `Semantics.step`, or glue languages outside Lean 4 and pure-`std` Rust. The one exception is `env/Dockerfile`, which defines the static musl `curl` and differential-test reference build and is not an input of any proof build (the differential test's own git-ignored Lean modules are generated from the Core-IR it exports).
- Non-reproducible hardening patches: an upstream bug is patched **only** if directly reproducible via the `curl` CLI under Release-mode ASan/UBSan/LSan ([AGENTS.md](../AGENTS.md) §5).

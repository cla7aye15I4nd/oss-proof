# Targets, Current State & Roadmap

This is the **single source of truth** for what `oss-proof` is aiming at, where every piece stands today, and what happens next.
- Rules & UB definitions: [UB-STANDARD.md](UB-STANDARD.md)
- Semantics & TCB architecture: [SEMANTICS.md](SEMANTICS.md)
- Agent & coding discipline: [AGENTS.md](../AGENTS.md)

---

## 1. Mission & End Targets

**Mission.** One fixed, executable C2y semantics in Lean 4, and on top of it:
1. a **whole-program memory-safety theorem** (`Spec.ContractSafety` on `main(argc, argv)`) for the `curl` command-line tool; and
2. real, Release-mode ASan/UBSan/LSan-reproducible memory-safety bugs in `curl` and its dependencies (upstream patches under `patch/`).

**Decisions in force (2026-12-09).**

| Decision | Consequence |
|---|---|
| **`curl` is the first and only proof target** | no stepping-stone program; every engine feature is justified by a curl function that needs it |
| curl is proved in **upstream's default resolver configuration (threads)** | the non-threaded resolver installs a `SIGALRM` handler that calls `siglongjmp` on every serial transfer, which is undefined behaviour; so the semantics gains threads, and a data race is undefined behaviour |
| The program logic is rebuilt on **Iris** (Lean 4 port, `iris-lean`); existing proofs are not a constraint | the spike of Phase 0 passed on reaching the trusted statement; proof cost is still open; fallback in §6 |
| Kernel TCB cap is **5,000 LOC**; gaps are closed by modelling, not by assumption | signals are modelled (S1); the rows of §4 are work items, not caveats |
| What runs is what is proved; `projects/curl/Dockerfile` is the differential-test reference only | unchanged |

**Proof object: curl-core.** The pinned static musl build of [`projects/curl/Dockerfile`](../projects/curl/Dockerfile) — HTTP/1 only (`http`, `https`, `file`); mbedTLS, zlib, libpsl; no assembly, no SIMD intrinsics; upstream's default threaded resolver; curl and the three libraries at their upstream head commits of 2026-12-09, musl at its head. Checked on the binary (2026-12-09): it reports `AsynchDNS`, creates resolver threads on a name lookup, installs no `SIGALRM` handler, and links neither `siglongjmp` nor `sigsetjmp`; the only disposition seen is `SIGPIPE` → `SIG_IGN` (the passphrase-prompt handler of the earlier OpenSSL build is gone); `cpuid`, AES-NI and SSSE3 instructions are absent from the binary.

| ID | Target | Done When |
|---|---|---|
| **T1** | **Sound, fixed C2y semantics with threads** | no open row in §4; Kernel TCB ≤ 5,000 LOC |
| **T2** | **Iris-based program logic** | a rule for every IR construct curl uses, sequential and concurrent; adequacy into `Spec.ContractSafety` with standard axioms only; old logic removed |
| **T3** | **Run = prove** | curl-core and its libraries run on `Semantics.step` + `Libc.call` and agree with the native reference binary on curl's test suite |
| **T4a** | **curl theorem** | `Curl.Final.safety`: `main` is safe for every input, environment, signal timing and thread schedule; the only assumptions are the specifications of the library functions curl calls (69 today) |
| **T4b** | **Whole program** | those specifications are proved; zero function-level assumptions |
| **T5** | **Audit tier** | curl with all protocols keeps running in CI; candidates found by proofs, hazard scans or sanitizer builds are reported only under [AGENTS.md](../AGENTS.md) §5 |

---

## 2. Current State Snapshot (2026-12-10)

| Area | Status | Verified Facts |
|---|---|---|
| **Kernel TCB** | Green | **2,063 / 5,000 LOC** (`Core` + `Semantics` + `Spec`); asynchronous signal delivery modelled; single-threaded |
| **Compiler & Libc TCB** | Green | `tools/src/c2lean/*.rs` **8,526 LOC**; `lean/Libc*.lean` **2,500 LOC**; 236 compiled musl TUs in `Musl.All` and 3 in the glibc bridge `Musl.Glibc` (linked only for programs translated against glibc headers); `projects/musl/*.c` (1,881 lines of hand-written replacements) is trusted in practice, see E2 |
| **Gate** | Green | `lake build` (CoreLoader, DemoCli, Curl), `lake test` (Rust 62/62, Litmus 79/79, `tests/sem-diff` 81/81, `check-arch`, `check-tcb`: both final theorems use only standard axioms), corpus 1,414 passed / 0 mismatches (2026-12-10) |
| **curl's test suite on curl-core** | 879 / 894 locally on tests 1 to 3500; CI on the whole suite: 893 pass with the 16 known gaps excluded (2026-12-10) | the model runs the image's translation of curl (236 TUs) with mbedTLS (116), zlib (15), libpsl (2) and `Musl.All`, no glibc bridge; the native reference passes 893 of the same 894 tests (host without stunnel). The 15 are the work list of Phase 4 |
| **curl's test suite on curl-full** (audit tier, T5) | CI: 16 `curl-cli-diff` shards | upstream head, glibc-header translation, linked with `Musl.Glibc` + `Musl.All` |
| **Existing logic & proofs** | To be replaced | first-order `Heap → Prop` logic (`Logic/Soundness` 10,388 lines); 18 curl functions proved at ≈ 10 proof lines per IR statement; `Curl.Final.safety` holds with 4 internal assumptions |
| **Iris-based logic** | In the repository, being built (2026-12-10) | `iris-lean` `0e7603a8`, `batteries` `b4b25a38`, `Qq` `ff055a2f` pinned in `lake-manifest.json`; Iris builds from source in 115 s, peak 2,163 MiB (623 jobs, watchdog-measured, `LEAN_NUM_THREADS=2`; the root's `-M 3072 -j 2` does not apply to packages); `Logic/{Lang,Heap,WP,Adequacy,Contract,Libc,Auto}` 3,740 lines; rules for assignment, `if`, `while`, `switch`, `break`/`continue`, load, store, call and return of program functions (direct or through a pointer, recursion by Löb), calls of external functions from their `LibcSound` descriptions; `Logic.contractSafety_of_proved` derives `Spec.ContractSafety` from proved functions, with `ensures` read in the final memory; `Logic.Auto` is a first symbolic executor in MetaM on the proof mode (`wp_start`, `wp_step`, `wp_run`, `wp_call`, `wp_bind`) for statements whose expressions do not read memory and for loads and stores of a struct field (`fieldPt`, `Logic/WP/Field.lean`); `DemoCli.IrisProof.safety` is the statement of `DemoCli.Final.safety` proved on it (file of 127 lines against 333; elaboration 1.7 s against 0.8 s; peak 2,014 MiB against 1,705 MiB, most of it loading imports); `Curl.IrisProof.Dynbuf` proves `curlx_dyn_init`, `curlx_dyn_len`, `curlx_dyn_ptr` and `curlx_dyn_uptr` against `Curl.Code.CurlxDynbuf`, for every program and external model (84 lines for the four with their specifications against 149 in `DynbufAuto.lean`; the file of 149 lines elaborates in 2.4 s, peak 2,043 MiB; `DynbufAuto.lean` with all 12 functions, 2,121 lines: 4.5 s, peak 2,110 MiB); not yet: scopes, `goto`, varargs, `exit`, bit-fields, loads of globals and external calls in the executor, the other 8 `dynbuf` functions; `check-arch` keeps the packages out of every trusted layer and `Libc` out of everything but `Logic.Libc`; `check-tcb`: all 662 declarations of the logic, 45 of `DemoCli.IrisProof` and 47 of `Curl.IrisProof` use standard axioms only |
| **curl-core reference build** | Builds, translates, exports its test tree | curl `b3ade9c1` (8.24.1-DEV), mbedTLS `ae4c2b25` (4.3.0, development head), zlib `358aaf67`, libpsl `06ea770d`, musl `7813e91`, all pinned by commit; HTTP/1 only; threaded resolver on; translated in the image with 0 errors: curl 236 / 236, mbedTLS with TF-PSA-Crypto 116 / 116, zlib 15 / 15, libpsl 2 / 2 TUs; the image also builds curl's test servers and exports `runtests.pl` with them |

**Measured size of the proof.**

| Quantity | Value |
|---|---|
| curl functions (source level) | 2,506 (reachability from `main` not re-measured for this build) |
| curl statements | 104,374 |
| real loops (source estimate) | ≈ 1,170 |
| functions in the static binary | 2,812 (curl 1,415 · mbedTLS 967 · musl 395 · zlib 18 · libpsl 17); the earlier OpenSSL build of the same curl had 12,280, of which OpenSSL 10,325 |
| library interface used by curl | 69 functions (mbedTLS 57 · zlib 6 · libpsl 6) |
| call graph | 1,666 functions in 10 acyclic layers (731 leaves) · 189 on call cycles · 847 above a cycle |
| function tables (dynamic dispatch) | 358 entries; 979 indirect call sites, ≈ 694 of them allocator callbacks |
| resolver thread code | `asyn-thrdd.c`, `thrdpool.c`, `thrdqueue.c`, `curl_threads.c`: 65 functions, 1,931 statements (measured on the earlier HTTP/2 build); ≈ 25 of them run on worker threads |
| proof cost today | `DynbufAuto.lean`: 2,121 lines for 12 functions (≈ 210 statements) |

**C constructs curl uses that have no rule today** (functions): bit-fields 820 · address-taken locals 593 (212 with more than one) · `goto` 233 · `continue` 79 · varargs 35 · dispatch through 358 table entries · mutual recursion 189 · threads, mutexes, condition variables, atomics.

**How curl's threads behave** (read from the 8.23.1-DEV tree; to be re-read at the pin): only the main thread creates threads (at most 2 per easy handle's multi, 20 per real multi); shared state sits behind two mutexes (pool, queue); three lock-free reads touch fields that never change after publication; work items move between threads by list insertion and removal under a lock; release `curl` sets quick-exit, **detaches** its resolver threads and never joins them, so `main` can return while a worker is inside `getaddrinfo`. No data race was found in that code.

---

## 3. Architecture on Iris

The trusted statement does not change in kind: the final theorem is `Spec.ContractSafety … Libc.call` over our own semantics. Iris lives entirely in the untrusted layer and is checked by the Lean kernel.

| Layer | Content | Trusted |
|---|---|---|
| `Core`, `Semantics`, `Spec`, `Libc` | IR, `step`, thread pool, theorem statement, libc/syscall/pthread model | **yes** |
| `Logic/Lang` | the semantics as an Iris thread-pool language: a thread is (statement, frame stack, per-thread state); a primitive step is `∃ oracle, step …`; undefined behaviour is stuckness; `pthread_create` forks | no |
| `Logic/Heap` | resource algebra for C memory: byte-level points-to with fractions, block tokens (heap / stack / global, size) for `free`, persistent read-only facts; typed, field, bit-field and array points-to derived from bytes; state interpretation tying it to `Mem` | no |
| `Logic/WP` | weakest precondition for IR statements with one postcondition per exit (normal, `break`, `continue`, `return`, `goto` label); loops, recursion and backward `goto` by Löb induction; function specifications as persistent propositions, so direct, indirect and table calls use one rule | no |
| `Logic/Conc` | lock invariants for mutexes, condition variables, thread creation / join / detach with ownership transfer, exclusive-owner rules for atomics, invariants for signal-handler flags | no |
| `Logic/Libc` | specifications of the `Libc.call` externals | no |
| `Logic/Adequacy` | a proved `wp` of `main` ⟹ `Spec.ContractSafety`, through Iris's thread-pool adequacy | no |
| `Logic/Auto` | MetaM automation on the Iris proof mode: symbolic execution, call rule with frame inference, registered struct invariants, loop-invariant library, segment-wise proving of big functions | no |
| `Projects/Curl/{Code,Spec,Proof,FinalTheorem}` | generated code, specifications, proofs, assembly | no |

What Iris supplies and we stop building ourselves: the separation-logic proof mode (no heap variables in proofs), ghost state and invariants, fractional ownership, higher-order specifications (curl's 358 table entries, callbacks with `void *` user data), Löb induction, thread-pool adequacy.

What Iris does not supply: C semantics, a memory resource for our block/byte model, C-specific rules, automation.

Known mismatch: Iris is affine, so a proof does not show absence of leaks. The theorem claims absence of undefined behaviour; leak-freedom stays a testing concern (LSan) until a linear discipline is added.

Policy changes this required (done 2026-12-10 with the first Iris code): pinned Lean dependencies `iris-lean`, `batteries`, `Qq` in `lakefile.toml` and `lake-manifest.json` (AGENTS.md §1); the `check-arch` barrier table of AGENTS.md §2 has a row for the new layer and forbids the packages in every trusted layer, in compiled C and in the old logic; `check-tcb` walks the whole dependency closure (including the packages, constructors, recursors and opaque bodies) and reports the new layer's adequacy theorem beside the project theorems.

While both logics exist, the new layer sits beside the old one under the same Lake library `Logic` and reuses the old heap model (`Logic.Soundness.Heaplet`, `Heaplet.Holds`) as its resource algebra, so every memory fact already proved against `Semantics.step` is reused, not re-proved.

---

## 4. Soundness Ledger: What Is Trusted, What Is Checked

| Link | Trusted or checked | Evidence / gate |
|---|---|---|
| C source → Core-IR (`c2lean`) | **trusted** | differential tests vs Clang `-O0` ASan/UBSan and `-O2`; **not yet audited** |
| Core-IR → `.olean` (`CoreLoader`) | kernel-checked | one definition per unit |
| what runs = what is proved | by construction for the units a proof imports; **not yet for curl-core** | executor and proofs import the same `.olean`s; one executor. The curl-core test run uses the image's translation; the five units the proofs use are an older glibc-header translation (2 of them identical to it), and the two link differently (row E8) |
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
| **E3** | `c2lean` silently drops `constructor`, `destructor`, `cleanup` attributes; start-up state is the static initialiser | open |
| **E4** | A `va_list` stays usable after its variadic function returns | open |
| **E5** | A backward `goto` past an uninitialised declaration keeps the old value (C makes it indeterminate) | open, to be confirmed by a test |
| **E6** | `Libc.call`: unmodelled `syscall()` numbers return `ENOSYS` instead of UB; `setenv`/`unsetenv` keep stale pointers valid; `write` to fd 1/2 is never short; `mmap`/`munmap`/`mprotect` ignore flags and partial ranges; `recvmsg` writes no control data; `getcwd(NULL, n)` follows glibc; `errno` not set on some failures; result ranges narrower than Linux (`sysconf`, `getaddrinfo` length, `readdir` fields) | open, 19 items |
| **E7** | `volatile` is dropped by `c2lean`; needed for the `sig_atomic_t` exception of S1 | open |
| **S2** | Model libc vs binary libc: start-up, syscall wrappers, allocator, stdio internals, thread primitives are modelled, not translated | open; a gate lists every musl object of the reference binary as compiled, modelled, or boundary |
| **S4** | `relaxed` rows of UB-STANDARD (misaligned pointer formation, strict aliasing, unsequenced side effects, `restrict`) | accepted, stated with the theorem |
| **S6** | Assembly is not translated | accepted; curl-core is built without assembly, musl's assembly objects are modelled. One exception: an `asm` statement with an empty template and no output operand is translated as a no-op (mbedTLS's `mbedtls_platform_zeroize` optimisation barrier) |
| **E8** | **Linking.** A C record type has no linkage, and curl-core with mbedTLS and musl completes 19 tags differently in different units (`psa_global_data_t` is 568 bytes in one file and 368 in another; `MBEDTLS_PRIVATE` member names; musl's public `struct _IO_FILE`). The executor's linker (`CoreLoader.Macro.linkTUArray`) keeps such a record under a name of its own in its unit; `Core.linkTUs`, which the theorems are stated over, takes the first record per tag, so the same units linked by it are a different program. Units with the same file name also share a `static` name space (a `static` symbol is named by file base name): 11 names such as `md5.c`, `psl.c`, `strerror.c` occur twice among curl, its libraries and musl; no two of those units define the same `static` name today, and nothing checks it | open — found 2026-12-10 |
| **E9** | **Integer to pointer.** mbedTLS masks pointers through `uintptr_t` (Spectre v1 countermeasure, on by default); rule PTR-18 makes the conversion back undefined, so every TLS handshake stops there | open — decide between modelling the conversion and building the reference with `-DMBEDTLS_SPECTRE_V1_COUNTERMEASURES=0` (the model then completes a TLS 1.3 handshake) |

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
2. **Threads** (S5): a pool layer over the unchanged `step` — per-thread stack depth, `errno` and active-signal list; scheduling through the oracle; **data race = undefined behaviour**; `pthread_create/join/detach/self`, mutexes, condition variables, `pthread_once`, thread-specific data modelled in `Libc` (musl's own thread code is not compiled: it is racy under strict C11); process end with live detached threads. Design estimate: kernel ≈ +190 LOC, Libc ≈ +460 LOC. The single executor iterates the pool step. Litmus and `tests/sem-diff` thread tests against a TSan reference build.
3. **Remaining rows**: E4, the `syscall()` row of E6, E7 with the `sig_atomic_t` exception, E5, E2 (count the wrappers as a TCB tier, then replace each by real musl or route it through the oracle), the other E6 rows.
4. **Audit of `c2lean`**: the lowering of every construct against the semantics, with a regression test per finding.

Every fix lands with its UB-STANDARD row and tests.

### Phase 2 — Logic core on Iris → T2
1. `Logic/Lang`, `Logic/Heap`, `Logic/WP`: multi-exit weakest precondition; rules for every statement and expression form of the IR, including bit-fields on the storage unit, scopes with any number of address-taken locals, `switch`, `goto`, varargs; function specifications; `Logic/Libc`; `Logic/Adequacy`. *Done 2026-12-10:* the judgment `wpA` over an abstract environment; assignment, `if`, `while`, `switch`, `break`/`continue`, load, store; function specifications as persistent propositions (`fnHolds`), one call rule for direct calls and calls through a pointer, return, recursion by Löb (`fnHolds_rec`); one rule for every external function (`wpA_call_ext`, from a `c99ExtValid` fact; `Logic.Libc` lists `malloc`, `calloc`, `realloc`, `free`, `memcpy`, `memset`, `strlen` for `Libc.call`); adequacy with the final memory (`c_adequacy`, on `wp_strong_adequacy_gen`) and the assembly `contractSafety_of_proved`. *Open:* scopes, `goto`, varargs, `exit`, bit-fields.
2. `Logic/Conc`: the concurrent rules of §3.
3. Re-prove `DemoCli.Final.safety` and the 12 `dynbuf` functions on the new logic; remove the old `Logic/Interface`, `Logic/Soundness` and the proofs that depend on them; update `check-arch`, AGENTS.md §2, SEMANTICS.md. *Done 2026-12-10:* `DemoCli.IrisProof.safety`, the same statement, by `contractSafety_of_proved` (`clamp_count` by its specification, the loop of `main` by Löb induction with the invariant of `DemoCli.Math`); the first-order proof stays beside it; `curlx_dyn_init`, `curlx_dyn_len`, `curlx_dyn_ptr`, `curlx_dyn_uptr` in `Curl.IrisProof.Dynbuf`. *Open:* the other 8 `dynbuf` functions (they load the allocator globals, call `free` and `realloc` through them and reason about the bytes of the buffer); the removal (the new logic still takes the abstract values, the pure evaluator and the `@[c_vc]` lemmas from `Logic/Interface`, and the heap model and step lemmas from `Logic/Soundness`).

Steps 1 and 3 need only the sequential semantics and can run beside Phase 1.

### Phase 3 — Automation
Symbolic executor over the proof mode; call tactic with specification lookup and frame inference; registry of struct invariants with automatic fold/unfold; loop-invariant library (array scan, list walk, buffer append, C-string scan); automatic segmentation of large functions at labels and loop heads with per-segment diagnostics; shape-only specifications by default.
*Started 2026-12-10:* `Logic/Auto.lean` (statement-head-directed rule selection, evaluation of expressions and casts by the `@[c_vc]` simp set with `omega`, case split at an undecided branch, call tactic, loads and stores of struct fields by lookup of the field assertion); frame inference at calls, struct predicates with automatic fold and unfold, loads of globals and external calls are not in it yet.
*Benchmarks:* the 12 `dynbuf` functions in ≤ 300 proof lines (today 2,121); then the 731 leaf functions of curl, recording the share that needs no hand-written proof. The mass proof of Phase 5 does not start before these are met.

### Phase 4 — Run = prove → T3
Generate `Code/` from the reference image (musl headers) for curl and its three libraries; run curl's test suite on the semantics with a deterministic scheduler in the harness and compare with the native binary; CI switches its proof object to curl-core. Runs beside Phases 2–3.

*Done 2026-12-10:* the image translates curl, mbedTLS, zlib and libpsl and exports the IR, the native binary and curl's test tree; `oss-proof diff --only projects --ir-root` generates the Lean modules; `run-curl-worker --lib` links the three libraries as archives in front of `Musl.All`; CI has the jobs `curl-core-build` and `curl-core-diff` (8 shards). Commands and the result table are in [projects/curl/README.md](../projects/curl/README.md) §1.

*Work list* (tests of curl's suite the model does not pass: 15 of the 894 that run locally among tests 1 to 3500, and test 5029 found by the first CI run of the whole suite; the list CI excludes):

| Tests | Cause | Closed by |
|---|---|---|
| 20, 241, 1083, 1084, 1085 | name resolution runs in a second thread | Phase 1 (S5); the harness then needs the deterministic scheduler and a wall-clock limit per invocation |
| 61, 73, 977, 1136, 1476, 1629 | libpsl forms a pointer before the start of an array (C17 6.5.6p8); not visible to ASan/UBSan, so not reportable under AGENTS.md §5 | owner's decision: keep as a documented finding, or carry a patch in the reference build |
| 1696, 5029, and the 51 HTTPS tests once stunnel is installed | row E9 | owner's decision on E9 |
| 357, 3228 | more than 120 s on the model; both pass with `--fuel 20000000000 --timeout 900` (634 s together) | executor speed, or a CI step of their own with that limit |
| 1679 | fails on the native reference too | nothing to do in the model |

*Still open for T3:* row E8; the proof units are not the image's translation (2 of 5 identical); `__builtin_assume` (mbedTLS `cmac.c`) and `__builtin_ia32_pause` (curl's spin lock, x86 intrinsic, reached only under contention) are called by linked code and have no rule in `Libc.call`; no test reaches either.

### Phase 5 — curl's own code → T4a
Demand flows down from `main`, proofs flow up from the leaves. The work list is the list of function specifications `Curl.Final.safety` still assumes beyond the library functions; progress is its length. Continuous assembly: after every module the final theorem is re-instantiated against the real linked program.
1. Layers 0–9 (1,666 functions on no call cycle), `curlx/` first.
2. The 189 functions on call cycles and the 847 above them (multi state machine, connection filters, protocol handlers), with the 358 table entries specified once per table.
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
| Automation effort underestimated; curl is 104,374 statements | Phase 3 benchmarks | the mass proof waits for the benchmarks; no manual mass proving |
| mbedTLS is not the TLS library most curl installations use | by choice | stated with the theorem; the OpenSSL build stays in the audit tier (T5) |
| Affine logic lets leaks through | by design | LSan in differential tests; linear discipline as later work |

---

## 7. Explicit Non-Goals

- Functional correctness beyond what a public contract's `ensures` states.
- Weak-memory behaviour of atomics (non-`seq_cst` orders are treated as plain accesses, which is stricter than C11), or verifying Clang itself (see [UB-STANDARD.md](UB-STANDARD.md) §4).
- Any second interpreter, policy switches on `Semantics.step`, or glue languages outside Lean 4 and pure-`std` Rust. The one exception is `projects/<P>/Dockerfile`, which defines the differential-test reference build and is not an input of any proof build (the differential test's own git-ignored Lean modules are generated from the Core-IR it exports).
- Non-reproducible hardening patches: an upstream bug is patched **only** if directly reproducible via the `curl` CLI under Release-mode ASan/UBSan/LSan ([AGENTS.md](../AGENTS.md) §5).

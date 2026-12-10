# Targets, Current State & Roadmap

This is the **single source of truth** for what `oss-proof` is aiming at, where every piece stands today, and what happens next.
- Rules & UB definitions: [UB-STANDARD.md](UB-STANDARD.md)
- Semantics & TCB architecture: [SEMANTICS.md](SEMANTICS.md)
- Agent & coding discipline: [AGENTS.md](../AGENTS.md)

---

## 1. Mission & End Targets

**Real-world mission:** Use Lean 4 formal memory-safety verification and executable C2y differential testing as a single unified footprint over unmodified C (`curl` CLI + its latest-commit Linux x86-64 no-asm dependencies) to:
1. Prove genuine whole-program memory safety (`Spec.ContractSafety` on `main(argc, argv)` with 0 internal assumptions), and
2. Surface real, Release-mode ASan/UBSan/LSan-reproducible memory-safety bugs reachable via the `curl` CLI (upstream patches under `patch/`).

| ID | Target | Done When |
|---|---|---|
| **T1** | **Sound, fixed C2y semantics & single `.olean` IR** | Zero soundness gaps in [UB-STANDARD.md](UB-STANDARD.md); Kernel TCB ≤ 2,000 LOC; proofs & execution share identical `CoreLoader` `.olean`s |
| **T2** | **Slim TCB (musl C + minimal syscalls)** | Pure-C libc (`StringExt`, `Format`, `Stdio`, calendar/`qsort`/`inet`) compiled from **musl C** into `Core.IR`; Lean `Libc` TCB shrinks from 11.2k → ~2k LOC (`Alloc` + `MemStr` + ~50 Linux syscalls) |
| **T3** | **Full-stack `curl` CLI execution & bug-finding** | 100% green 16-shard standalone `curl` CI + full Option-A dependency stack (OpenSSL, zlib/brotli/zstd, nghttp2/nghttp3/ngtcp2, libssh2, libpsl, libidn2, c-ares, gsasl, krb5, openldap) running under `diff-curl` & `footprint` |
| **T4** | **Compositional proof engine & `Curl.Final.safety`** | Piecewise `VCGen` + struct-by-value contracts + `LibcSound` summaries over the slim syscall TCB prove `Curl.Final.safety` with `extraTUs = []` |

---

## 2. Current State Snapshot (2026-12-10)

| Area | Status | Verified Facts |
|---|---|---|
| **Kernel TCB** | **Green** | **1,990 / 2,000 LOC** (`Core` + `Semantics` + `Spec`); all P0 soundness fixes landed (dead-ptr roundtrip, strict `isFlexField` + C17 §6.7.2.1p16 union bounds, `const`/`roRanges`, pairwise-disjoint `baseAddr`, scoped `goto`); O(1) FBIP `RC = 1` memory writes |
| **Unified `.olean` IR** | **Green** | `CoreLoader` (`core_tu` + `exprToTU`) compiles all **236** `curl` TUs (`Curl.Code.All`) and **235** `musl` TUs (`Musl.All`, 0 TCB) into kernel-checked `.olean`s; execution (`diff-curl`) and proofs share identical definitions |
| **Compiler & Libc TCB** | **Phase 2 Done** | Compiler `tools/src/c2lean/*.rs`: **8,270 LOC**; `lean/Libc*.lean`: **2,477 LOC** (**-77.9%**, down from **11,185 LOC** across 10 slimmed files: `Alloc`, `MemStr`, `Builtins`, and thin Linux x86-64 syscalls) |
| **Differential Testing** | **Green** | Rust unit tests **56/56**; Litmus **69/69**; local `tests/sem-diff/` **77/77**; Cerberus + GCC-Torture **1,405 / 1,611** pass in **27.9 s** (**0 mismatches, 0 missed UB**, 197 strict/unmodelled extra UB, 9 OOF) |
| **Standalone `curl` CLI Suite** | **Green (17/17 CI)** | All **16 `curl-cli-diff` shards** + `verify` green in CI on `Curl.Code.All` + `Musl.All`; live `diff-curl` smoke (`30` tests): **30/30 PASS (0 UB, 0 OOF, 0 leaks, 236 MiB RSS)** |
| **Formal Proofs (`Curl`)** | **Phase 4a Done** | **18 functions** proved & gated (`main`, `main_checkfds`, `tool_init_stderr`, `curlx_mstotv`, `curlx_tvtoms`, `curlx_strcopy`, plus all **12** core `curlx/dynbuf.c` functions: `init`, `free`, `reset`, `ptr`, `uptr`, `len`, `take`, `setlen`, `tail`, `dyn_nappend`, `addn`, `add` via `Curl.Final.dynbuf_suite_sound`); 0-TCB `Logic.Interface.Auto` engine (`wp_auto`, `sep_cancel`, framed WP, 1,669 LOC) |

---

## 3. Phased Roadmap (Strict Execution Order)

### Phase 1 — Rock-Solid Grounded Baseline *(Completed)*
- 17/17 green CI across `verify` + all **16 `curl-cli-diff` shards** on `Curl.Code.All` `.olean`.

### Phase 2 — TCB Slimming via Compiled musl C *(Completed — 11,185 → 2,477 LOC, -77.9%)*
Replaced pure user-space C logic in `lean/Libc/` with **235 compiled musl C `.olean` TUs** (`lean/Musl/All/*.lean`, 0 TCB) running on `Semantics.step` while preserving strict Block memory & provenance:
- **Retained in Lean `Libc` TCB (`2,477 LOC`, 10 files):** `Alloc.lean` (68 LOC: `malloc`/`calloc`/`realloc`/`free`), `AllocExt.lean` (`mmap`/atomics), `MemStr.lean` (128 LOC: hot byte primitives), `Builtins.lean` (83 LOC), and thin Linux x86-64 syscall primitives (`PosixFd`/`PosixFs`/`PosixNet`/`PosixSys`).
- **Completed slices:**
  1. **Slice 2a (`11,185 → 8,536 LOC`)**: `AliasAttr` (`weak_alias`) support in `c2lean`, 119 musl TUs (`string`, `stdlib`, `ctype`, `fnmatch`, `time`, `inet_*`/`ns_*`, `qsort`/`bsearch`).
  2. **Slice 2b (`8,536 → 6,661 LOC`)**: +52 musl TUs (IEEE-754 `<math.h>`, `strtod`/`floatscan`, TRE `regex`, `glob`, `sleep`/`usleep`, `sig*set`, single-threaded `pthread_*`/`iconv*`/`setlocale`/`gettext`/`dl*`).
  3. **Slice 2c (`6,661 → 2,477 LOC`)**: +64 musl TUs (real `<stdio.h>` `FILE*`, `vfprintf`/`vfscanf`/`snprintf`/`sscanf`/`fmemopen`/`getline`, `atexit`/`exit`, and pure-C POSIX wrappers for `reallocarray`, `time`/`gettimeofday`, `getentropy`/`arc4random*`, `putenv`/`secure_getenv`, `getpw*`, `pipe`, `mkstemp`, `send`/`recv`, `epoll_create`, `gethostby*`/`getservby*`).

### Phase 3 — Full-Stack Option-A Attack Surface & Bug Hunting
1. Build and translate latest-commit Linux x86-64 **no-asm** dependencies (OpenSSL, zlib, brotli, zstd, nghttp2, nghttp3, ngtcp2, libssh2, libpsl, libidn2, libunistring, c-ares, gsasl, krb5, openldap) directly into `.olean` modules via `oss-proof footprint` + `CoreLoader`.
2. Run expanded `curl` CLI test suites (HTTP/2, HTTP/3, TLS, SSH, KRB5, LDAP, compression) and Core-IR hazard/reachability audits to discover genuine Release-mode ASan/UBSan/LSan-reproducible bugs; emit upstream-format patches under `patch/`.

### Phase 4 — Automated Bottom-Up Proof Engine → `Curl.Final.safety` (`extraTUs = []`) *(Phase 4a Completed, Phase 4b Next)*
1. **Logic & Automation (`Phase 4a` — Completed)**:
   - Extended `Logic.Interface.WPRules` / `LibcAxioms` and proved sound in `Logic.Soundness` (`wp_label`, `wp_call_ext_exit`, `wp_do_while_zero_*`, `wp_call_ext_indirect`, `ExitAxioms` / `c99ExitAxioms`).
   - Built 0-TCB heap-aware MetaM proof automation engine (`lean/Logic/Interface/Auto.lean`, 1,669 LOC): reflective AC `sep_cancel`, `wp_eval` with O(n) `AbsEnv` lookup projection, `wp_step`/`wp_auto` symbolic execution over struct-field/global/pointer loads & stores, `ifElse`, `scope`, and `do { } while (0)`.
   - Validated on real unmodified upstream `curl/lib/curlx/dynbuf.c` (`lean/Projects/Curl/Proof/DynbufAuto.lean`, 2,121 LOC, ~9.4 s build): all **12** core functions (`curlx_dyn_init`, `free`, `reset`, `ptr`, `uptr`, `len`, `take`, `setlen`, `tail`, `dyn_nappend`, `addn`, `add`) proved against `Curl.Math.Dynbuf.DynbufModel` and instantiated end-to-end in `Curl.Final.dynbuf_suite_sound` (including the real upstream `curlx_dyn_setlen` precondition `0 < m.allc ∨ m.data.length < set`).
2. **Bottom-up verification (`Phase 4b` — Next)**: add `goto`/CFG + bitfield + struct-copy + multi-local `scope_addr` rules as needed, then scale from `curlx/dynbuf` → containers (`llist`/`hash`/`slist`/`bufq`) → URL/HTTP/1.1/transfer core → `src/tool_*` CLI frontend → retire all 4 assumptions in `ToolMainInternalDeps` until `Curl.Final.safety` holds with `extraTUs = []`.

---

## 4. Explicit Non-Goals

- Functional correctness beyond what a public contract's `ensures` states.
- Concurrency, asynchronous signal handlers, or verifying Clang itself (see [UB-STANDARD.md](UB-STANDARD.md) §4).
- Any second interpreter, policy switches on `Semantics.step`, or glue languages outside Lean 4 and pure-`std` Rust.
- Non-reproducible hardening patches: an upstream `curl` bug is patched **only** if directly reproducible via the `curl` CLI under Release-mode ASan/UBSan/LSan ([AGENTS.md](../AGENTS.md) §5).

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

## 2. Current State Snapshot (2026-12-09)

| Area | Status | Verified Facts |
|---|---|---|
| **Kernel TCB** | **Green** | **1,990 / 2,000 LOC** (`Core` + `Semantics` + `Spec`); all P0 soundness fixes landed (dead-ptr roundtrip, strict `isFlexField` + C17 §6.7.2.1p16 union bounds, `const`/`roRanges`, pairwise-disjoint `baseAddr`, scoped `goto`); O(1) FBIP `RC = 1` memory writes |
| **Unified `.olean` IR** | **Green** | `CoreLoader` (`core_tu` + `exprToTU`) compiles all **236** `curl` TUs into `Curl.Code.All` `.olean` in ~50 s; execution (`diff-curl`) and proofs use the exact same kernel-checked definitions |
| **Compiler & Libc TCB** | **Audited (needs slimming)** | Compiler `tools/src/c2lean/*.rs`: **7,968 LOC**; `lean/Libc*.lean`: **11,185 LOC** (416 externals) — both explicitly reported in `[check-tcb]` |
| **Differential Testing** | **Green** | Rust unit tests **52/52**; Litmus **69/69**; local `tests/sem-diff/` **73/73**; Cerberus + GCC-Torture **1,400 / 1,606** pass in **1.01 s** (**0 mismatches, 0 missed UB**, 199 strict/unmodelled extra UB, 7 OOF) |
| **Standalone `curl` CLI Suite** | **Verifying in CI** | All 27 previously failed IPv6/UDS/`--create-dirs` regressions + all 15 heavy/OOF cases pass locally (**0 UB, 0 OOF, 0 leaks**); 16-shard `Curl.Code.All` CI active |
| **Formal Proofs (`Curl`)** | **Early Stage** | **6 functions** proved & gated (`main`, `main_checkfds`, `tool_init_stderr`, `curlx_mstotv`, `curlx_tvtoms`, `curlx_strcopy`); `curlx/dynbuf` has math model (`Curl/Math/Dynbuf.lean`); 4 open-world callees remain in `ToolMainInternalDeps`; 12 externals in `LibcRel`; struct-by-value contracts & piecewise `VCGen` not yet built |

---

## 3. Phased Roadmap (Strict Execution Order)

### Phase 1 — Rock-Solid Grounded Baseline *(Current — Completing Now)*
1. Verify 100% green CI across `verify` + all **16 `curl-cli-diff` shards** on `Curl.Code.All` `.olean`.
2. Reclaim ~30–40 LOC of additional headroom in the Kernel TCB (`1,990 → ~1,950 / 2,000`) when next editing `Semantics/`.

### Phase 2 — TCB Slimming via Compiled musl C *(Next Priority)*
Move pure user-space C logic out of the Lean `Libc` TCB (`11,185 → ~1,500–2,000 LOC`) while preserving our strict Block memory model:
- **Keep in Lean `Libc` TCB (~1.5k–2k LOC):**
  - `Alloc.lean` (68 LOC: `malloc`/`calloc`/`realloc`/`free` — block-creation primitives; never compile `mallocng`),
  - `MemStr.lean` (128 LOC: hot byte primitives — avoids musl's 8-byte SWAR OOB reads),
  - ~50 thin Linux syscall primitives (`openat`, `read`, `write`, `close`, `lseek`, `fstat`, `socket`, `connect`, `sendto`/`recvfrom`, `poll`, `clock_gettime`, `exit`, ...).
- **Replace with compiled musl C (`Core.IR` `.olean`s, 0 `Libc` TCB LOC) in 3 incremental slices:**
  1. **Slice 2a — `c2lean` prep + pure algorithms**: add ~15-line `AliasAttr` (`weak_alias`) support in `c2lean`, replace `syscall_arch.h` (no inline asm) & single-threaded `__pthread_self()`, compile musl `string` (non-SWAR), `stdlib` (`strtol`/`strtod`/`qsort`/`bsearch`), `ctype`, `fnmatch`, `time` (`gmtime`/`mktime`/`strftime`), and `inet_pton`/`inet_ntop` → delete ~4,500 LOC from `Libc/`.
  2. **Slice 2b — `Stdio` + `Format`**: compile musl `stdio` (`FILE*` buffering) and `vfprintf`/`snprintf`/`sscanf` (`LDBL_MANT_DIG == 53` double path) → delete ~2,300 LOC from `Libc/`.
  3. **Slice 2c — Thin POSIX syscalls**: slim remaining `PosixFs`/`PosixNet`/`PosixSys` wrappers down to raw syscall contracts → `Libc` TCB ≤ 2,000 LOC.

### Phase 3 — Full-Stack Option-A Attack Surface & Bug Hunting
1. Build and translate latest-commit Linux x86-64 **no-asm** dependencies (OpenSSL, zlib, brotli, zstd, nghttp2, nghttp3, ngtcp2, libssh2, libpsl, libidn2, libunistring, c-ares, gsasl, krb5, openldap) directly into `.olean` modules via `oss-proof footprint` + `CoreLoader`.
2. Run expanded `curl` CLI test suites (HTTP/2, HTTP/3, TLS, SSH, KRB5, LDAP, compression) and Core-IR hazard/reachability audits to discover genuine Release-mode ASan/UBSan/LSan-reproducible bugs; emit upstream-format patches under `patch/`.

### Phase 4 — Automated Bottom-Up Proof Engine → `Curl.Final.safety` (`extraTUs = []`)
1. **Logic upgrades**: add struct/union-by-value contracts (`PureEval.hasAbsVal`), prove `LibcSound` summaries for the slimmed ~50-syscall + allocator `Libc` TCB, and implement compositional / piecewise `VCGen` (T5) for large functions (`operate`, `getparameter`, `Curl_http`).
2. **Bottom-up verification**: prove `curlx/dynbuf` → containers (`llist`/`hash`/`slist`/`bufq`) → URL/HTTP/1.1/transfer core → `src/tool_*` CLI frontend → retire all 4 assumptions in `ToolMainInternalDeps` until `Curl.Final.safety` holds with `extraTUs = []`.

---

## 4. Explicit Non-Goals

- Functional correctness beyond what a public contract's `ensures` states.
- Concurrency, asynchronous signal handlers, or verifying Clang itself (see [UB-STANDARD.md](UB-STANDARD.md) §4).
- Any second interpreter, policy switches on `Semantics.step`, or glue languages outside Lean 4 and pure-`std` Rust.
- Non-reproducible hardening patches: an upstream `curl` bug is patched **only** if directly reproducible via the `curl` CLI under Release-mode ASan/UBSan/LSan ([AGENTS.md](../AGENTS.md) §5).

# Safety Model, TCB Boundaries & Verification Policy (`curl-proof`)

This document describes the strict shared-model projects and the Debian curl integration target. The whole-library zlib example documents its own semantics and source identity. [zlib example](../examples/zlib/README.md)

## 1. Safety Properties Guaranteed

For verified translation units under `Goal.curl_cli_safety`, Lean's kernel checks that execution from any valid CLI entry state (`ValidCliEntry`) satisfies:

1. **Spatial & Temporal Memory Safety (`C99.Sem.Safe`, `X86_64.Sem.AsmSafe`)**: no out-of-bounds reads/writes, use-after-free, null dereferences, unaligned scalar accesses, writes to `.ro` segments, or corrupted sequence-point modifications (`ModSet.conflicts`).
2. **Strict C17 Pointer Semantics**: `C99.Policy.strictC17` sets:
   - `allowAddZeroAny = false` (no arithmetic on null or non-array pointers, even `+ 0`),
   - `allowNullDiffNull = false` (no `NULL - NULL` subtraction).
   - **Recorded UB Exceptions**: `0` exceptions currently permitted. Any future exception discovered in an upstream project must either be patched via `patches/<project>.patch` / `patches/<project>-strict.patch` or explicitly documented in this table before relaxing `strictC17`.
3. **Arithmetic & Control-Flow Safety**: no signed integer overflow, division/modulo by zero, invalid shift amounts, missing non-void return values, or corrupted x86-64 callee-saved registers / `%rsp`.
4. **Bounded Termination (`TerminatesSafely` / `AsmTerminatesSafely`)**: when OS input streams have a finite read budget (`os0.readBudget.isSome`), execution terminates cleanly without hanging.
5. **Leak Freedom (`NoHeapLeak`)**: every `.heap` block allocated during execution is tracked in the component's ownership set (`EmptySet` on clean process/handle teardown).

## 2. Trusted Computing Base (TCB)

Only the following files are trusted; all proofs in `C99/Proof/`, `C99/Logic/`, `X86_64/Proof.lean`, and the project libraries (`Curl/`, `Zlib/`, `OpenSSL/`, …) are machine-checked by Lean and replayed by `leanchecker --fresh`:

| Layer | Modules | Role | Audit Limit |
| :--- | :--- | :--- | :--- |
| Core C99 Semantics & Emitter | `C99.AST`, `Mem`, `Libc`, `Semantics`, `EmitC`, `C99` | LP64 C99 operational semantics & 1-to-1 C printer | ≤ 3,000 LOC |
| Core X86-64 Semantics & ABI | `X86_64.AST`, `Semantics`, `ABI`, `EmitAsm`, `X86_64` | x86-64 semantics over `C99.Mem`, System V bridge, GAS printer | ≤ 800 LOC |
| Contract Interface | `C99.DSL.Contract` | Generic `FnContract` record | Isolated from apps |
| Spec & Manifest | `Spec.Memory`, `Component`, `Compose`, `CurlSafety` | Memory predicates, composition lemmas, `Goal.curl_cli_safety` | ≤ 600 LOC |
| External Compiler & Assembler | Clang / GAS + ELF linker | Translates 1-to-1 `.c`/`.s` to `.o`; checked by `cmp -s` against pinned upstream builds | External binary audit |

## 3. Patch Policy (`patches/<project>.patch`, `patches/<project>-strict.patch`)

Upstream C/assembly UB found by formalization or by the sanitizer hunt is fixed in at most two `git format-patch -n --stdout` mbox files per project (`[PATCH 1/X]`..`[PATCH X/X]`, one commit per logical fix), split by the kind of fix:

| File | Kind | Criterion | Applies on |
| :--- | :--- | :--- | :--- |
| `patches/<project>.patch` | real harm | On the pinned x86-64 default build some input makes the machine behaviour differ from the intended semantics: invalid memory access, a wrong value that is then used, a crash. | the pinned commit |
| `patches/<project>-strict.patch` | strict C17 | UB by the letter of the standard with no machine-level effect on that build: an out-of-bounds pointer formed but never dereferenced, `NULL ± 0`, `NULL - NULL`, a call through an incompatible function-pointer type, a misaligned scalar access. | `patches/<project>.patch` (or the pinned commit if there is none) |

When the kind is in doubt, the fix goes in `patches/<project>.patch`. The proofs and the byte-identity checks target the tree with both series applied.

Current patch sets (`H` = real harm, `S` = strict):

| Project | File | Commits | Fixes |
| :--- | :--- | :--- | :--- |
| `zlib` | [`patches/zlib.patch`](../patches/zlib.patch) | H 6 | Ported from `zlib-lean`: `gzseek64`, `gzread`, `gzwrite`/`gzputc`/`gzvprintf`/`gzprintf`, `gzoffset64`, `deflateBound` `Z_FIXED`, `deflateBound` gzip `extra_len`. |
| `zlib` | [`patches/zlib-strict.patch`](../patches/zlib-strict.patch) | S 1 | `inflateSync`: `strm->next_in += len` with `next_in == Z_NULL` and `len == 0`. Reached with `inflateInit`, `inflatePrime(strm, 16, 0)`, `inflateSync` on a zeroed stream; operands observed at the statement ([`docs/repro/zlib-inflateSync.c`](../docs/repro/zlib-inflateSync.c)). |
| `curl` | [`patches/curl-strict.patch`](../patches/curl-strict.patch) | S 1 | `inet_pton6`: pointer formed past the end of `tmp[]` (`lib/curlx/inet_pton.c`). |
| `libpsl` | [`patches/libpsl.patch`](../patches/libpsl.patch) | H 1 | `psl.c` `is_ip6`: the eight-group limit was not checked after `::` in the eighth position. Found while proving the function; reproduced on the pinned commit through the public API only: `psl_is_cookie_domain_acceptable(psl, "1:2:3:4:5:6:7::8:9:1.2.3.4", "2.3.4")` returns 0 (the host name is taken for an IP address) and 1 after the fix ([`docs/repro/libpsl-is_ip6.c`](../docs/repro/libpsl-is_ip6.c)); a host name of `1:2:3:4:5:6:7::` followed by 2^31 groups overflows the `int` group counter (UBSan, `psl.c:1704:17`). |
| `libpsl` | [`patches/libpsl-strict.patch`](../patches/libpsl-strict.patch) | S 2 | `lookup_string_in_fixed_set.c`: out-of-bounds pointer arithmetic and `NULL + n`; `psl.c`: label scan pointer stepped below the start of `domain`. |
| `libidn2` | [`patches/libidn2-strict.patch`](../patches/libidn2-strict.patch) | S 1 | `bsearch` comparators called through an incompatible function-pointer type (`lib/tables.c`, `lib/tr46map.c`). |
| `krb5` | [`patches/krb5.patch`](../patches/krb5.patch) | H 1 | `g_seqstate_check`: shift of the replay bitmap by 64 or more bits (peer-controlled sequence number). |
| `krb5` | [`patches/krb5-strict.patch`](../patches/krb5-strict.patch) | S 3 | `rtree_hier_realms`, `k5_iov_cursor_get`/`put`, SPAKE group state: `NULL + 0`, `NULL - NULL`, pointer below the array start. |
| `openldap` | [`patches/openldap-strict.patch`](../patches/openldap-strict.patch) | S 1 | liblber: `NULL - NULL` on an unallocated `BerElement` (`encode.c`, `io.c`, `lber-int.h`). |
| `zstd` | [`patches/zstd-strict.patch`](../patches/zstd-strict.patch) | S 13 | `NULL - NULL` / `NULL + 0` on fresh contexts and `(NULL, 0)` buffers in the decoder and the streaming compressor; adds `ZSTD_maybeNullPtrDiff()`. |
| `openssl` | [`patches/openssl-strict.patch`](../patches/openssl-strict.patch) | S 2 | Misaligned `uint32_t` MAC stores in the AES-CBC-HMAC multiblock path; `mem_ctrl` pointer subtraction with a NULL operand. |

### 3.1 Known UB not patched yet

These were found by the 2026-11-25 sanitizer hunt and are **not** covered by any patch or recorded exception; they block `Goal.curl_cli_safety` until resolved.

| Where | UB | Status |
| :--- | :--- | :--- |
| `openssl`, 99 library call sites in 9 families (`block128_f`, generic `d2i`/`i2d`, ASN.1 stack free, `X509V3_EXT_METHOD`, digest/provider dispatch, …) | Call through an incompatible function-pointer type (strict kind). | Scoped, not fixed: 197 callee functions measured, ≈ 950–1,250 changed lines estimated. Decision pending: patch or recorded exception. |
| gnulib `unistr/u32-to-u8.c:62` (`u32_to_u8`, called from libidn2 `_tr46`) | `NULL + 0` (strict kind). | Not patchable in the `libidn2` repository: the file is generated from gnulib at bootstrap, and Debian links libunistring instead. Outside the 14 pins. |
| `zstd` `virtualStart` / `ZSTD_window_t.base` | Deliberate out-of-object pointer arithmetic (`ZSTD_ALLOW_POINTER_OVERFLOW_ATTR`). | By design upstream; invisible to sanitizers; needs a modelling decision. |
| `zstd` `zstd_decompress.c:1014` | Relational comparison of unrelated pointers. | Seen by reading only. |
| `openssl` `crypto/bio/bss_mem.c:281` | `NULL + num` after a caller orphans the `BUF_MEM` data. | Seen by reading only. |
- Object byte-identity (`cmp -s`) verifies that the Lean-encoded AST matches the **patched** upstream C / ASM object files bit-for-bit.

## 4. Planned TCB Extensions (Post-Wave 0)

To verify full `curl-cli` + TLS + HTTP/2/3 + threaded resolver behavior in Waves 1–7, the `C99.Libc` OS model will need safety-only extensions for POSIX/BSD sockets (`socket`, `connect`, `getsockopt`, `setsockopt`, `poll`/`select`, `recv`, `send`, `getaddrinfo`), file/time/env syscalls (`stat`, `getenv`, `clock_gettime`), signal masks, and bounded `pthread` / mutex primitives for `--enable-threaded-resolver`, plus `X86_64` extensions for AVX2/AES-NI/SHA/BMI2 OpenSSL and Zstd instructions.

# Top-Down Whole-Program Proof Plan: Debian Default `curl-cli`

This document describes the strict shared-model projects and the Debian curl integration target. The whole-library zlib example documents its own semantics and source identity. [zlib example](../examples/zlib/README.md)

The [execution roadmap](ROADMAP.md) defines the full-build Code generation gate and the order for proving libraries. The stages below describe the top-down architecture and its historical milestones.

This document defines the complete 4-stage **top-down** verification architecture for [`Curl.Target.Goal.curl_cli_safety`](../lean/projects/Curl/Target.lean): proving that Debian's default OpenSSL-flavour `curl-cli` and every library it links (C99 and x86-64 assembly) have **no memory safety errors (UB)**, **bounded termination** (under finite OS read/network budgets), and **no heap leaks**, with `0 sorry` and `0` custom `axiom`s under strict pointer provenance (`C99.Policy.strictC17 := { allowAddZeroAny := false, allowNullDiffNull := false }`).

Rather than verifying leaf functions ad-hoc bottom-up, we work **top-down first**:
1. Introduce and audit the exact upstream source & symbol closure.
2. Specify every component boundary and prove the top-down composition theorem (`Curl.TopDown`) *before* discharging full functional/safety proofs.
3. Translate reachable TUs and lock `.o` byte-identity (`make c-equal`, `make asm-equal`) alongside minimal TCB extensions.
4. Discharge every `ComponentVerified` proof and emit `patches/<project>.patch` (`[PATCH 1/X]`) whenever real C safety/leak fixes are needed.

---

## Top-Down Goal (`Curl.Target.Goal.curl_cli_safety`)

At process entry `main(argc, argv)` satisfying `ValidCliEntry`:
- **Safety**: `Safe prog strictC17 (curlExt asmProg prog) s0` (never reaches undefined behavior in C99, x86-64 ASM, or libc/POSIX external calls).
- **Bounded Termination**: `os0.readBudget.isSome → TerminatesSafely prog strictC17 (curlExt asmProg prog) s0`.
- **Zero Heap Leaks**: Every terminating execution `s0 ⟶* .returned ret m' os'` satisfies `NoHeapLeak m0 m' EmptySet`.

---

## Stage 1 — Upstream Introduction & Reachable Closure Inventory (Done)

All 14 pinned repositories declared in [`projects/sources.toml`](../projects/sources.toml) are fetched into `upstream/<repo>` (gitignored) via `make fetch`:

| Layer / Repo | Upstream Scope Observed | Pinned Dynamic / Reachable Entrypoints (Debian `x86_64-unknown-linux-gnu`) | Status |
| :--- | :--- | :--- | :--- |
| `curl` (`src/` + `lib/`) | `42` `src/*.c`; `194` `lib/**/*.c` (`126` `lib/`, `19` `curlx/`, `11` `vauth/`, `10` `vdns/`, `9` `vquic/`, `3` `vssh/`, `16` `vtls/`) | `/usr/bin/curl`: `60` `curl_*` symbols, `3` `zlib` symbols, ~`66` libc/POSIX (`145` total undefined dynamic symbols); `libcurl.so.4`: `536` undefined dynamic symbols; `vquic` also calls `nghttp3_*` & `ngtcp2_*` (`--with-nghttp3 --with-ngtcp2`) | Fetched; smoke proof (`CleanseCallerProof`) verified |
| `zlib` | `15` `.c` files (`zutil.c` + 14 core/gz files) | `inflate`, `inflateEnd`, `inflateInit_`, `inflateInit2_`, `inflateReset2`, `zlibVersion` (`patches/zlib.patch` `[1/6..6/6]`) | `zutil.c` translated, proved, byte-identical (`make c-equal`) |
| `libpsl` | `2` `.c` files (`psl.c`, `lookup_string_in_fixed_set.c`) | `6` symbols (`libpsl.so.5`) | `lookup_string_in_fixed_set.c` translated, proved (`LookupProof`, `LookupDriverProof`), `.o` byte-identical (`patches/libpsl-strict.patch` `[1/2]`) |
| `libidn2` | `14` `.c` files in `lib/` (`12` runtime + `2` build-time table generators) | `4` symbols (`libidn2.so.0`: `idn2_check_version`, `idn2_free`, `idn2_lookup_ul`, `idn2_to_unicode_8z8z`) | Fetched |
| `brotli` | `12` `.c` files in `c/{common,dec}/` | `5` symbols (`libbrotlidec.so.1`: `BrotliDecoderCreateInstance`, `DecompressStream`, `DestroyInstance`, `GetErrorCode`, `Version`) | Fetched |
| `zstd` | `8` `.c` in `lib/common/` + `4` `.c`, `1` `.S` (`huf_decompress_amd64.S`) in `lib/decompress/` | `5` symbols (`libzstd.so.1`: `ZSTD_createDStream`, `ZSTD_decompressStream`, `ZSTD_freeDStream`, `ZSTD_isError`, `ZSTD_versionNumber`) | Fetched |
| `nghttp2` | `26` `.c` files in `lib/` | `47` symbols (`libnghttp2.so.14`) | Fetched |
| `nghttp3` | `31` `.c` files in `lib/` | `nghttp3_*` HTTP/3 + QPACK calls observed in `upstream/curl/lib/vquic/*.c` | Fetched |
| `ngtcp2` | `47` `.c` files in `lib/` + `crypto/ossl/` | `ngtcp2_*` + `ngtcp2_crypto_ossl_*` QUIC calls observed in `upstream/curl/lib/vquic/*.c` | Fetched |
| `openssl` | Reachable TLS/crypto C + x86-64 perlasm closure | `181` `libcrypto` + `66` `libssl` symbols (including `OPENSSL_cleanse`) | `OPENSSL_cleanse` ASM proved & byte-identical (`make asm-equal`) |
| `libssh2` | `31` `.c` files in `src/` | `63` symbols (`libssh2.so.1`) | Fetched |
| `rtmpdump` | `5` `.c` files in `librtmp/` | `10` symbols (`librtmp.so.1`) | Fetched |
| `krb5` | Reachable GSSAPI / Kerberos closure | `11` symbols (`libgssapi_krb5.so.2`) | Fetched |
| `openldap` | Reachable `libldap` + `liblber` closure | `20` `libldap` + `6` `liblber` symbols | Fetched |

---

## Stage 2 — Top-Down Specification & Composition Architecture (Done)

All 15 component boundaries (`curl-cli`, `libcurl`, and the 13 libraries) and the N-component composition reduction are formalized and kernel-checked (`0 sorry`, `0` custom `axiom`):

1. **N-Component Composition ([`Spec.Compose`](../lean/framework/C99/Composition.lean))**:
   Added `StackView`, `StackInv`, `ComponentStackVerified`, `stackInv_init_of_verified`, and `stackInv_empty_owned`.
2. **Library Specs (`lean/projects/<Project>/Code/Component.lean`)**:
   Defined `ClientView`, `isEmpty`, audited symbol lists, and `Spec.Component` builders for all 13 libraries (`Zlib`, `Libpsl`, `Libidn2`, `Brotli`, `Zstd`, `Nghttp2`, `Nghttp3`, `Ngtcp2`, `OpenSSL`, `Libssh2`, `Rtmpdump`, `Krb5`, `OpenLDAP`).
3. **`libcurl` & `curl-cli` Specs ([`Curl.Lib.Spec`](../lean/projects/Curl/Code/Lib.lean), [`Curl.Cli.Spec`](../lean/projects/Curl/Code/Cli.lean))**:
   Modeled handle inventories and `cliMainContract` (`main(argc, argv)` requiring `ValidCliEntry` assumptions and ensuring `v' = CliView.empty`).
4. **Top-Down Reduction Theorem ([`Curl.TopDown`](../lean/projects/Curl/Proofs/TopDown.lean))**:
   Proved `Curl.TopDown.curl_cli_safety_of_stack`: `DebianStackVerified` across all 15 components + verified ASM contracts implies `Curl.Target.Goal.curl_cli_safety`.

---

## Stage 3 — TCB Extensions, 1-to-1 Translation & Binary Equivalence (Next)

Keep TCB bounds strict (`Core C99 ≤ 3,000 LOC`, `Core X86_64 ≤ 800 LOC`, `Spec/* ≤ 600 LOC`, `0` app tokens):
1. **`C99.Libc` Extensions**: Add safety-only POSIX/libc contracts as TUs require them (`socket`, `connect`, `getsockopt`, `setsockopt`, `send`, `recv`, `poll`, `getaddrinfo`, `freeaddrinfo`, `open`, `fstat`, `pread`, `getenv`, `clock_gettime`, threaded resolver `pthread_*` stubs).
2. **`X86_64` Extensions**: Add only the x86-64 instructions used by `zstd` (`huf_decompress_amd64.S`) and reachable `openssl` perlasm routines (`AES`/`GCM`, `SHA`, `ChaCha20`/`Poly1305`, `X25519`/bignum).
3. **1-to-1 Translation & `.o` Byte-Identity (Tiers 1–6)**:
   - **Tier 1**: `zlib` (15 `.c` files), `libpsl` (2 `.c` files), `libidn2` (runtime `.c` + generated tables).
   - **Tier 2**: `brotli` (`c/common`, `c/dec`), `zstd` (`common` + `decompress` + `huf_decompress_amd64.S`).
   - **Tier 3**: `nghttp2`, `nghttp3`, `ngtcp2` (`lib` + `crypto/ossl`).
   - **Tier 4**: `openssl` reachable C99 + ELF x86-64 ASM closure.
   - **Tier 5**: `libssh2`, `rtmpdump`, `krb5`, `openldap` reachable closures.
   - **Tier 6**: `libcurl` + `curl-cli`.
   - Every translated TU must pass Clang `-O3 -std=gnu17` `.o` byte-identity (`cmp -s`) against `upstream/<repo>` in `scripts/verify.sh`.

---

## Stage 4 — Bottom-Up Proof Discharge & Upstream Patches

Discharge `FuncBodySpec` / `ComponentVerified` obligations leaf-by-leaf up to `Curl.TopDown`:
- Whenever verification uncovers genuine C UB, strict-provenance pointer arithmetic issues (`allowAddZeroAny = false` / `allowNullDiffNull = false`), signed overflow, or missing cleanup on error paths, fix them in minimal commits recorded as a single mbox `patches/<project>.patch` (`[PATCH 1/X]`, `From: oss-proof <noreply@example.invalid>`).
- Every milestone closes with all 5 gates green and pushed to `main`:
  1. `make build` (`lake build --wfail ...`)
  2. `make asm-equal` & `make c-equal`
  3. `make check-tcb`
  4. `make check-kernel` (`leanchecker --fresh`)
  5. `git am patches/<project>.patch` on clean upstream clones for any added/modified patch file.

---

## Cross-Cutting Track — Proof & Translation Infrastructure Optimization

Rather than treating the initial `C99` / `C99.Proof` infrastructure as fixed, we continuously optimize both the proof automation and AST translation pipeline (strictly inside non-TCB `C99.Proof.*` and `scripts/`, leaving Core TCB bounds and soundness untouched):

1. **Decouple `C99.Proof` imports for build & `leanchecker` speed**:
   Keep lightweight `VCGen` proof paths separate from monolithic `Hoare.lean` / `AutoWP.lean` so individual TU proof modules compile and replay under `leanchecker --fresh` quickly.
2. **Upgrade `C99.Proof.VCGen` for curl-scale C idioms**:
   Add direct sound VC rules for `goto` error-cleanup ladders, `switch` state machines, indirect function-pointer / vtable dispatch (`Curl_ssl`, `Curl_cftype`, `nghttp2`/`nghttp3`/`ngtcp2` callbacks), precomputed struct-field offset lemmas, and `bv_decide`/`omega` leaf automation so proof size scales linearly with C LOC instead of manual `WPTerm.of_det` stepping.
3. **Mechanical Clang AST → `C99.DSL` translation tooling (`scripts/c2lean.py`)**:
   Automate 1-to-1 `C99.DSL` and header struct generation from `clang -Xclang -ast-dump=json`, immediately validated by `make c-equal` (`cmp -s` on `.o`).
4. **N-component & callback-aware composition (`Spec.Compose`)**:
   Generalize binary `compose_two_components` to stacks/lists of `Component`s (`StackInv`, `ComponentStackVerified`) so 15-component composition requires zero quadratic boilerplate.

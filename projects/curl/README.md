# `curl` Builds, Configurations & Contract

Platform throughout: **Linux x86-64 (LP64), Clang, no assembly**. Upstream: `https://github.com/curl/curl.git`.

Three build configurations exist. Only the first is the program the final theorem is about.

| Configuration | File | Role | State (2026-12-09) |
|---|---|---|---|
| **curl-core** | [../../Dockerfile](../../Dockerfile), [curl-core.cfg](curl-core.cfg) | **the proof object** and the differential-test reference for it | image builds (`--target curl-bin` for standalone static `curl`, default `export` for full IR+tests); curl and its three libraries translate (369 source files, 0 errors); the model passes 893 tests of curl's suite with 16 known gaps left out (2026-12-10, §1); CI jobs `curl-core-build` and `curl-core-diff` |
| curl-full | [curl-full.cfg](curl-full.cfg) | audit tier: upstream head on the runner's glibc, every stand-alone protocol, no TLS, no zlib, single-threaded resolver; linked with the glibc bridge `Musl.Glibc` | 16 CI shards (`curl-cli-diff`) |
| Profile 0 | [project.cfg](project.cfg) | early minimal HTTP/1.1 configuration picked up by `oss-proof diff --only projects` when `build/curl-profile0` exists | superseded by curl-core |

---

## 1. curl-core: the proof object

A fully static `curl` built from pinned sources against the same musl libc source the model compiles.

| Component | Pin | Notes |
|---|---|---|
| curl | `b3ade9c1` (8.24.1-DEV) | protocols `http`, `https`, `file`; HTTP/1 only; cookies, proxies, HSTS, alt-svc, Unix sockets, IPv6, gzip |
| mbedTLS | `ae4c2b25` (4.3.0, with its TF-PSA-Crypto submodule) | `MBEDTLS_HAVE_ASM` and `MBEDTLS_AESNI_C` off |
| zlib | `358aaf67` (1.4.0.1) | `Z_NO_ADLER32_SIMD` |
| libpsl | `06ea770d` (0.23.3) | built-in suffix list, no IDN library (`runtime=no`) |
| musl | `7813e91` + [`projects/musl/musl-ub.patch`](../musl/musl-ub.patch) | static |

Pins are the upstream head commits of 2026-12-09. To move a pin, change the `ARG …_COMMIT` line, rebuild, and re-run the checks below.

**Why this shape.**
- *musl, static*: the model runs libc as compiled C; the reference binary must link the same libc source.
- *Threaded resolver (upstream default)*: the synchronous resolver interrupts `getaddrinfo` with a `SIGALRM` handler that calls `siglongjmp`, which is undefined behaviour under [docs/UB-STANDARD.md](../../docs/UB-STANDARD.md).
- *mbedTLS instead of OpenSSL*: the whole binary has 2,809 function symbols (curl 1,415 · mbedTLS 967 · musl 387 · zlib 18 · libpsl 17 · toolchain 5; re-measured 2026-12-10) and curl calls 69 library functions (mbedTLS 57 · zlib 6 · libpsl 6). The same curl with OpenSSL has 12,280 functions, 10,325 of them OpenSSL, and calls 224 OpenSSL functions.
- *No assembly, no SIMD*: the translator handles C only.

**Build.**

```bash
# Standalone static musl `curl` binary (one command)
docker build --target curl-bin -t oss-proof-curl .
docker run --rm oss-proof-curl -V

# Full differential-test reference bundle (binary, linker map, Core-IR, test servers)
docker build --output build/curl-core-musl .
```

The build context is the repository root filtered by [../../.dockerignore](../../.dockerignore). Output in `build/curl-core-musl/`:

| File | Content |
|---|---|
| `bin/curl` | the native reference binary |
| `curl.map` | linker map: which function of which library was linked |
| `lib/*.a` | libcurl, mbedTLS, zlib, libpsl, musl libc |
| `ir/curl-core/`, `ir/mbedtls/`, `ir/zlib/`, `ir/libpsl/` | Core-IR (`*.json`) of every source file of curl (236), mbedTLS with TF-PSA-Crypto (116), zlib (15) and libpsl (2), translated inside the image by this repository's `c2lean` through [curl-core.cfg](curl-core.cfg), [mbedtls.cfg](../mbedtls/mbedtls.cfg), [zlib.cfg](../zlib/zlib.cfg), [libpsl.cfg](../libpsl/libpsl.cfg); 0 translation errors |
| `curl/` | curl's source tree merged with its build tree: `tests/runtests.pl`, the test data, the static test servers (`tests/server/servers`), `src/curlinfo`, `curl-config`, the generated manual pages. `runtests.pl` runs from `curl/tests` |
| `curl_config.h`, `VERSIONS` | configuration and resolved versions |

The image is the **differential-test reference only**: no proof build reads from it. Lean is not available inside the Alpine image; the image produces binaries and IR, and the host generates the differential test's Lean modules from that IR and runs `cproof`.

**Run curl's test suite on the model.** The model executes the Core-IR of the same sources the reference binary was built from: curl-core, with mbedTLS, zlib and libpsl as archives linked on demand, then `Musl.All`. No glibc bridge is linked.

```bash
# 1. Lean modules from the image's Core-IR (all four directories are git-ignored):
#    lean/Curl/Code/All/, lean/Mbedtls/All/, lean/Zlib/All/, lean/Libpsl/All/
./tools/target/release/oss-proof diff --only projects --ir-root build/curl-core-musl/ir \
  --project projects/curl/curl-core.cfg --project projects/mbedtls/mbedtls.cfg \
  --project projects/zlib/zlib.cfg --project projects/libpsl/libpsl.cfg

# 2. Build them, one target at a time (AGENTS.md §4)
for t in Musl cproof CurlAll Mbedtls Zlib Libpsl; do
  ./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 --timeout-secs 1800 -- \
    env LEAN_NUM_THREADS=2 lake build $t
done

# 3. curl's own runtests.pl with the model standing in for the curl binary
./tools/target/release/oss-proof diff-curl --module Curl.Code.All \
  --lib Mbedtls.All --lib Zlib.All --lib Libpsl.All \
  --curl-tests build/curl-core-musl/curl/tests --ref-curl build/curl-core-musl/bin/curl \
  --tests "1 to 19" --fuel 3000000000 --timeout 120 --verbose
```

`lean/Curl/Code/All/` holds either this configuration or curl-full (§2), whichever was generated last. `CPROOF_UB_TRACE=1` in the environment makes every run a diagnosis run: slower, and undefined behaviour is reported with the statement and call stack it was reached at instead of `reached ub`. `--exclude "<numbers>"` leaves tests out of a run.

**Result of 2026-12-10** (host without stunnel; `--fuel 3000000000 --timeout 120`; tests 1 to 3500). The native reference binary runs 894 of the 1,791 tests (the others need protocols, a debug build or stunnel) and passes 893. The model runs the same 894 and passes 879:

| Cause | Tests | Count |
|---|---|---|
| A host name is resolved in a second thread; the model has one thread ([docs/PLAN.md](../../docs/PLAN.md) S5). `pthread_create` fails, curl waits for the resolver: tests 20 and 241 end with "Resolving timed out", the `--interface <name>` tests block in `poll` | 20, 241, 1083, 1084, 1085 | 5 |
| libpsl `psl_unregistrable_domain` decrements a pointer to one before the start of the domain string (`for (p = domain + strlen(domain) - 1; p >= domain; p--)`), undefined by C17 6.5.6p8 and reported by the model. The same tests pass under Release-mode ASan/UBSan, which has no check for it, so nothing is reported upstream ([AGENTS.md](../../AGENTS.md) §5) | 61, 73, 977, 1136, 1476, 1629 | 6 |
| mbedTLS masks a pointer through `uintptr_t` as a Spectre v1 countermeasure (`MBEDTLS_CT_NULLIFY_IF_SPECULATING`); converting the masked integer back is rule PTR-18 of [docs/UB-STANDARD.md](../../docs/UB-STANDARD.md), where the model is stricter than C. Every TLS handshake reaches it (test 5029, above the range run locally, stops at the same macro in `mbedtls_psa_ecp_load_representation`: found by CI, reproduced locally with `CPROOF_UB_TRACE=1`) | 1696, 5029 | 2 |
| More than 120 s on the model (1 MB upload with `--trace-ascii`; large request headers). Both pass with `--fuel 20000000000 --timeout 900`, in 634 s together | 357, 3228 | 2 |
| Fails on the native reference binary too; the model's output is identical to the native one | 1679 | 1 |

The 51 tests that need stunnel (HTTPS through curl's test servers) were skipped by `runtests.pl` on both sides. They would stop at the PTR-18 row: with mbedTLS translated with `-DMBEDTLS_SPECTRE_V1_COUNTERMEASURES=0` (an experiment outside the repository; the library calls that switch unsupported) the model completes a TLS 1.3 handshake and an HTTPS GET against `openssl s_server` in 31 s and under 300 million steps. Whether to model that conversion or to build the reference without the countermeasure is an open decision.

After the translator audit of the same day (three units of the translation changed) the whole suite was run again with the 16 tests of the table left out: 893 pass, 0 fail, 0 undefined behaviour, 0 out of fuel, 0 timeouts (local run; the CI run of the whole suite before the audit passed the same 893).

A transfer that waits for a thread can block for ever in a host system call. `diff-curl` therefore bounds every model invocation by wall clock: `--wall-secs <secs>` (default `2 × --timeout + 60`; `0` switches the limit off). `--timeout` alone only becomes curl's `--max-time`, which the model has to notice itself. At the limit `diff-curl` kills the shim and the worker, starts a new worker, writes a `"status":"timeout"` record to `ub_log.jsonl` and counts the test under `TIMEOUT` in the summary line (`"timeout"` and `"timeout_tests"` in `summary.json`), apart from `UB` and `OOF`; a run with a timeout exits non-zero. With `--timeout 120 --wall-secs 40` the five tests of the first row end as recorded failures in 203 s (2026-12-10; not run at the default limit of 300 s). CI leaves the tests of the table out with `--exclude` (`CURL_CORE_KNOWN_GAPS` in `.github/workflows/ci.yml`).

**Checks made on the binary of 2026-12-09** (re-run them after changing a pin or a switch):

```bash
build/curl-core-musl/bin/curl -V                 # Protocols: file http https; Features include AsynchDNS
nm build/curl-core-musl/bin/curl | grep -E ' (siglongjmp|sigsetjmp|__sigsetjmp|alarmfunc|atexit)$'   # expect nothing
objdump -d build/curl-core-musl/bin/curl | grep -c -E '\b(cpuid|aesenc|pclmulqdq|pshufb)\b'          # expect 0
strace -f -e trace=clone,clone3,rt_sigaction build/curl-core-musl/bin/curl -s -o /dev/null http://<a-host-name>:9/
#   expect: clone calls (resolver threads) and SIGPIPE -> SIG_IGN only, no SIGALRM handler
build/curl-core-musl/bin/curl -sS -o /dev/null -w '%{http_code}\n' --cacert /etc/ssl/certs/ca-certificates.crt https://example.com/
```

**Not done yet:** the model does not have threads, so a transfer that resolves a host name cannot run on it; HTTPS stops at the pointer masking described above; CI does not install stunnel.

---

## 2. curl-full: the audit tier

Upstream curl head built natively with glibc headers; the model executes it through the glibc ABI bridge `Musl.Glibc` (`projects/musl/musl-glibc.cfg`), an archive searched before `Musl.All`.

```bash
git clone --depth 1 https://github.com/curl/curl.git build/upstream/curl
cmake -S build/upstream/curl -B build/curl-full \
  -DCMAKE_C_COMPILER=clang -DBUILD_SHARED_LIBS=OFF -DBUILD_STATIC_LIBS=ON -DBUILD_TESTING=ON \
  -DCURL_ENABLE_SSL=OFF -DCURL_ZLIB=OFF -DCURL_BROTLI=OFF -DCURL_ZSTD=OFF \
  -DCURL_USE_LIBPSL=OFF -DCURL_USE_LIBSSH=OFF -DCURL_USE_LIBSSH2=OFF \
  -DCURL_USE_GSASL=OFF -DCURL_USE_GSSAPI=OFF -DUSE_LIBIDN2=OFF \
  -DUSE_NGHTTP2=OFF -DUSE_NGTCP2=OFF -DCURL_DISABLE_LDAP=ON \
  -DCURL_DISABLE_LDAPS=ON -DCURL_DISABLE_HTTPSIG=ON -DENABLE_THREADED_RESOLVER=OFF
cmake --build build/curl-full --target curl curlinfo servers generate-curl.1 curl-man curl-opts-man \
  curl-generate-curl-config.1 curl-generate-mk-ca-bundle.1 curl-generate-wcurl.1 -j 2

# Translate into lean/Curl/Code/All/ (git-ignored) and compile the .olean bundle
./tools/target/release/oss-proof diff --only projects --project projects/curl/curl-full.cfg
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CurlAll

# Run curl's own test suite with the model standing in for the curl binary
./tools/target/release/oss-proof diff-curl --module Curl.Code.All --lib Musl.Glibc --tests "1 to 20" --verbose
```

CI (`.github/workflows/ci.yml`, job `curl-cli-diff`) runs the whole suite in 16 shards with `--fuel 3000000000`. It stays beside curl-core as the audit tier ([docs/PLAN.md](../../docs/PLAN.md) T5): it covers the protocols curl-core is built without.

---

## 3. Sanitizer build for candidate upstream bugs

Per [AGENTS.md](../../AGENTS.md) §5 a candidate is reported or patched **only** if it reproduces through the `curl` CLI under Release-mode sanitizers (no `DEBUGBUILD`, no `DEBUGASSERT`):

```bash
-DCMAKE_BUILD_TYPE=Release \
-DCMAKE_C_FLAGS="-O2 -DNDEBUG -fsanitize=address,undefined -fno-omit-frame-pointer"
```

---

## 4. Public contract

Only `src/tool_main.c:main(int argc, char *argv[])` carries a contract ([lean/Curl/Code.lean](../../lean/Curl/Code.lean), presented in [lean/Curl/Contract.lean](../../lean/Curl/Contract.lean)):

```lean
c_contract "main" (argc : int, argv : char**) -> int
  requires argc >= 0 && posix_argv(argc, argv)
  ensures  no_ub
```

Specifications of internal functions live in `lean/Curl/IrisProof/` and are not trusted (0 TCB).

The five generated units the current proofs use (`ToolMain`, `ToolStderr`, `CurlxTimediff`, `CurlxStrcopy`, `CurlxDynbuf` under `lean/Curl/Code/`) belong to the curl-full configuration (`lean_existing_units` in `curl-full.cfg`), not to the curl-core image. The differential test of curl-core runs the image's translation of all 236 files and none of these five: `ToolMain` and `CurlxTimediff` are identical to it, `CurlxStrcopy` has the same function body, `ToolStderr` (both functions) and `CurlxDynbuf` (3 of 14 functions) differ (compared 2026-12-10). So "what runs is what is proved" does not hold for curl-core yet; regenerating the proof units from the reference image and re-proving them is part of Phase 4.

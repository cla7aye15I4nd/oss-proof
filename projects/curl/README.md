# `curl` Builds, Configurations & Contract

Platform throughout: **Linux x86-64 (LP64), Clang, no assembly**. Upstream: `https://github.com/curl/curl.git`.

Three build configurations exist. Only the first is the program the final theorem is about.

| Configuration | File | Role | State (2026-12-09) |
|---|---|---|---|
| **curl-core** | [Dockerfile](Dockerfile), [curl-core.cfg](curl-core.cfg) | **the proof object** and the differential-test reference for it | image builds; 236 / 236 curl source files translate; not yet executed on the model |
| curl-full | [curl-full.cfg](curl-full.cfg) | what CI's differential test runs today: upstream head on the runner's glibc, every stand-alone protocol, no TLS, no zlib, single-threaded resolver | 16 CI shards green |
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
- *mbedTLS instead of OpenSSL*: the whole binary has 2,812 functions (curl 1,415 · mbedTLS 967 · musl 395 · zlib 18 · libpsl 17) and curl calls 69 library functions (mbedTLS 57 · zlib 6 · libpsl 6). The same curl with OpenSSL has 12,280 functions, 10,325 of them OpenSSL, and calls 224 OpenSSL functions.
- *No assembly, no SIMD*: the translator handles C only.

**Build.**

```bash
docker build -f projects/curl/Dockerfile --output build/curl-core-musl .
```

The build context is the repository root filtered by [Dockerfile.dockerignore](Dockerfile.dockerignore). Output in `build/curl-core-musl/`:

| File | Content |
|---|---|
| `bin/curl` | the native reference binary |
| `curl.map` | linker map: which function of which library was linked |
| `lib/*.a` | libcurl, mbedTLS, zlib, libpsl, musl libc |
| `ir/curl/*.json` | Core-IR of every curl source file, translated inside the image by this repository's `c2lean` |
| `curl_config.h`, `VERSIONS` | configuration and resolved versions |

The image is the **differential-test reference only**: no Lean build reads from it. Lean is not available inside the Alpine image; the image produces binaries and IR, and the host runs `cproof`.

**Checks made on the binary of 2026-12-09** (re-run them after changing a pin or a switch):

```bash
build/curl-core-musl/bin/curl -V                 # Protocols: file http https; Features include AsynchDNS
nm build/curl-core-musl/bin/curl | grep -E ' (siglongjmp|sigsetjmp|__sigsetjmp|alarmfunc|atexit)$'   # expect nothing
objdump -d build/curl-core-musl/bin/curl | grep -c -E '\b(cpuid|aesenc|pclmulqdq|pshufb)\b'          # expect 0
strace -f -e trace=clone,clone3,rt_sigaction build/curl-core-musl/bin/curl -s -o /dev/null http://<a-host-name>:9/
#   expect: clone calls (resolver threads) and SIGPIPE -> SIG_IGN only, no SIGALRM handler
build/curl-core-musl/bin/curl -sS -o /dev/null -w '%{http_code}\n' --cacert /etc/ssl/certs/ca-certificates.crt https://example.com/
```

**Not done yet:** mbedTLS, zlib and libpsl are not translated in the image; the model does not have threads, so a transfer that resolves a host name cannot run on it; CI does not test this configuration.

---

## 2. curl-full: today's CI differential test

Upstream curl head built natively with glibc headers; the model executes it through glibc ABI shims in `projects/musl/`.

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

# Translate into lean/Projects/Curl/Code/All/ (git-ignored) and compile the .olean bundle
./tools/target/release/oss-proof diff --only projects --project projects/curl/curl-full.cfg
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CurlAll

# Run curl's own test suite with the model standing in for the curl binary
./tools/target/release/oss-proof diff-curl --module Curl.Code.All --tests "1 to 20" --verbose
```

CI (`.github/workflows/ci.yml`) runs the whole suite in 16 shards with `--fuel 3000000000`. This configuration will be replaced by curl-core ([docs/PLAN.md](../../docs/PLAN.md) Phase 4).

---

## 3. Sanitizer build for candidate upstream bugs

Per [AGENTS.md](../../AGENTS.md) §5 a candidate is reported or patched **only** if it reproduces through the `curl` CLI under Release-mode sanitizers (no `DEBUGBUILD`, no `DEBUGASSERT`):

```bash
-DCMAKE_BUILD_TYPE=Release \
-DCMAKE_C_FLAGS="-O2 -DNDEBUG -fsanitize=address,undefined -fno-omit-frame-pointer"
```

---

## 4. Public contract

Only `src/tool_main.c:main(int argc, char *argv[])` carries a contract (`lean/Projects/Curl/Code.lean`):

```c
c_fn int main(int argc, char *argv[])
  requires argc >= 0 && posix_argv(argc, argv);
  ensures  true;
```

Specifications of internal functions live in `lean/Projects/Curl/Proof/` and are not trusted.

The five generated units the current proofs use (`ToolMain`, `ToolStderr`, `CurlxTimediff`, `CurlxStrcopy`, `CurlxDynbuf` under `lean/Projects/Curl/Code/`) belong to the curl-full configuration (`lean_existing_units` in `curl-full.cfg`), not to the curl-core image; regenerating them from the reference image is part of Phase 4.

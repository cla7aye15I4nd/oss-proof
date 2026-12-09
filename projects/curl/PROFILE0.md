# `curl` Build Configurations & Verification Inventory

Target platform: **Linux x86-64 (LP64, no-asm)** compiled with Clang against upstream `curl` (`https://github.com/curl/curl.git`, cloned into `build/upstream/curl`).

---

## 1. Two Build Configurations

| Config | Build Dir | Purpose | Translation Output |
|---|---|---|---|
| **Full Standalone CLI** ([curl-full.cfg](curl-full.cfg)) | `build/curl-full` | Active CI & differential testing of upstream `tests/runtests.pl` (all standalone protocols: HTTP/1.1, FTP, SMTP, POP3, IMAP, RTSP, TFTP, DICT, FILE, GOPHER, MQTT, TELNET, WS, proxy, cookies, alt-svc) | **236** `Core.TranslationUnit` modules compiled directly into unified `Curl.Code.All` `.olean`s (`lean/Projects/Curl/Code/All/`, reusing the 5 checked-in proof modules under `lean/Projects/Curl/Code/`) |
| **Profile 0 Minimal** ([project.cfg](project.cfg)) | `build/curl-profile0` | Minimal HTTP/1.1 static CLI target for bottom-up formal verification (`Curl.Final.safety` with `extraTUs = []`) | 235 C units (132 non-empty `.o`: 40 `src/*.o` + 92 `lib/*.o`), 98 external ELF libc/POSIX symbols |

### Building & Running Standalone `curl` on `Semantics.step` (`curl-full`)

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

# Translate into lean/Projects/Curl/Code/All/ and compile unified .olean bundle
./tools/target/release/oss-proof diff --only projects --project projects/curl/curl-full.cfg
./tools/target/release/oss-proof watchdog --max-rss-mb 4096 --min-avail-mb 2048 -- \
  env LEAN_NUM_THREADS=2 lake build CurlAll

# Execute upstream curl CLI test suite on Curl.Code.All .olean
./tools/target/release/oss-proof diff-curl --module Curl.Code.All --tests "1 to 20" --verbose
```

### Release Sanitizer Build (For Validating Candidate Upstream Memory Bugs)

Per [AGENTS.md](../../AGENTS.md) §5, a candidate upstream memory bug is reported/patched **only** if directly reproducible through the `curl` CLI binary under Release-mode sanitizers (no `DEBUGBUILD`/`DEBUGASSERT`):

```bash
-DCMAKE_BUILD_TYPE=Release \
-DCMAKE_C_FLAGS="-O2 -DNDEBUG -fsanitize=address,undefined -fno-omit-frame-pointer"
```

---

## 2. Profile 0 External Symbol Inventory (98 ELF Symbols)

1. **Allocators (5):** `malloc`, `calloc`, `realloc`, `free`, `strdup`
2. **Memory / String / Formatting (22):** `memcpy`, `memmove`, `memset`, `memchr`, `memrchr`, `bcmp`, `explicit_bzero`, `strlen`, `strcmp`, `strncmp`, `strcasecmp`, `strchr`, `strrchr`, `strstr`, `strcspn`, `strspn`, `strpbrk`, `snprintf`, `strerror_r`, `strftime`, `qsort`, `setlocale`
3. **Stdio `FILE*` (22):** `stdin`, `stdout`, `stderr`, `fopen64`, `fdopen`, `freopen64`, `fclose`, `fread`, `fwrite`, `fgets`, `getc`, `fputc`, `fputs`, `putchar`, `puts`, `fflush`, `feof`, `ferror`, `fileno`, `fseek`, `fseeko64`, `ftell`
4. **POSIX FD & Filesystem (17):** `open64`, `close`, `read`, `lseek64`, `fcntl64`, `ioctl`, `fstat64`, `stat64`, `ftruncate64`, `mkdir`, `unlink`, `utimes`, `fsetxattr`, `isatty`, `tcgetattr`, `tcsetattr`
5. **Sockets & DNS (16):** `socket`, `connect`, `accept4`, `send`, `recv`, `poll`, `select`, `getsockopt`, `setsockopt`, `getsockname`, `getpeername`, `getaddrinfo`, `freeaddrinfo`, `getifaddrs`, `freeifaddrs`, `if_nametoindex`
6. **Time / Random / Env / Errno (10):** `time`, `gettimeofday`, `clock_gettime`, `gmtime_r`, `localtime_r`, `arc4random`, `getenv`, `geteuid`, `getpwuid`, `__errno_location`
7. **Signals & Sync-DNS Alarm (5):** `signal`, `sigaction`, `alarm`, `__sigsetjmp`, `siglongjmp`
8. **Mutex Stubs (2):** `pthread_mutex_init`, `pthread_mutex_destroy`

All 98 symbols (and 416 total C11/POSIX/glibc symbols across `curl-full`) are currently modelled in `lean/Libc/`, with Phase 2 ([docs/PLAN.md](../../docs/PLAN.md)) migrating pure-C libc routines into compiled musl C to shrink `Libc` TCB to ~50 thin Linux syscalls + allocator.

---

## 3. Public Formal Verification Contract (0 Internal TCB Specs)

Only `src/tool_main.c:main(int argc, char *argv[])` carries a public DSL contract:

```c
c_fn int main(int argc, char *argv[])
  requires argc >= 0 && posix_argv(argc, argv);
  ensures  true;
```

All internal `src/` and `lib/` summaries live strictly inside `lean/Projects/Curl/Proof/` (0 TCB).

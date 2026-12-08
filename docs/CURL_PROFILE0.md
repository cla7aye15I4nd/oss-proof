# `curl` Profile 0 Build Inventory (`http1-static-cli`)

Measured directly from pinned upstream `curl` commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6` (`8.23.1-DEV`, see [lakefile.toml](../lakefile.toml)) compiled with Clang on Linux x86-64.

## Build Configuration

- Static `libcurl` + real `curl` CLI executable (`-DBUILD_STATIC_LIBS=ON -DBUILD_SHARED_LIBS=OFF -DBUILD_CURL_EXE=ON`).
- Single-threaded synchronous DNS (`-DENABLE_THREADED_RESOLVER=OFF -DENABLE_ARES=OFF`).
- HTTP/1.1 core only (`Protocols: http ipfs ipns`, `Features: IPv6 Largefile threadsafe UnixSockets`), zero third-party non-libc libraries (TLS, zlib/zstd/brotli, SSH, LDAP, FTP, FILE, proxy, cookies, HSTS, alt-svc, MIME, netrc, HTTP/2, HTTP/3, libpsl, and libidn2 disabled).

Reproducible Release build (works directly or inside a volume-mounted Docker container):

```bash
cmake -S build/upstream/curl -B build/curl-profile0 \
  -DCMAKE_C_COMPILER=clang -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_STATIC_LIBS=ON -DBUILD_SHARED_LIBS=OFF -DBUILD_CURL_EXE=ON \
  -DENABLE_THREADED_RESOLVER=OFF -DENABLE_ARES=OFF \
  -DCURL_USE_OPENSSL=OFF -DCURL_USE_LIBPSL=OFF -DCURL_USE_LIBSSH2=OFF \
  -DCURL_DISABLE_FILE=ON -DCURL_DISABLE_FTP=ON -DCURL_DISABLE_TFTP=ON \
  -DCURL_DISABLE_LDAP=ON -DCURL_DISABLE_LDAPS=ON -DCURL_DISABLE_DICT=ON \
  -DCURL_DISABLE_TELNET=ON -DCURL_DISABLE_RTSP=ON -DCURL_DISABLE_POP3=ON \
  -DCURL_DISABLE_IMAP=ON -DCURL_DISABLE_SMTP=ON -DCURL_DISABLE_GOPHER=ON \
  -DCURL_DISABLE_MQTT=ON -DCURL_DISABLE_WEBSOCKETS=ON -DCURL_DISABLE_PROXY=ON \
  -DCURL_DISABLE_COOKIES=ON -DCURL_DISABLE_HSTS=ON -DCURL_DISABLE_ALTSVC=ON \
  -DCURL_DISABLE_DOH=ON -DCURL_DISABLE_MIME=ON -DCURL_DISABLE_NETRC=ON \
  -DCURL_DISABLE_HTTP_AUTH=ON -DCURL_DISABLE_AWS=ON -DCURL_DISABLE_HTTPSIG=ON \
  -DCURL_DISABLE_BINDLOCAL=ON -DCURL_DISABLE_SOCKETPAIR=ON \
  -DUSE_LIBIDN2=OFF -DUSE_NGHTTP2=OFF -DUSE_NGTCP2=OFF -DUSE_QUICHE=OFF \
  -DCURL_ZLIB=OFF -DCURL_BROTLI=OFF -DCURL_ZSTD=OFF
cmake --build build/curl-profile0 -j4
```

For checking whether any candidate memory bug is genuinely reproducible in Release mode via `curl` directly, configure a separate Release sanitizer build with:

```bash
-DCMAKE_BUILD_TYPE=Release \
-DCMAKE_C_FLAGS="-O2 -DNDEBUG -fsanitize=address,undefined -fno-omit-frame-pointer"
```

## Measured Footprint

- **235 compiled `.c` translation units** (`42` `src/*.c` + `193` `lib/*.c`, all translated cleanly by `oss-proof c2lean --core-json`), producing **132 non-empty object files**:
  - **40 non-empty `src/*.o` CLI frontend units** (`src/tool_main.c`, `src/tool_operate.c`, `src/config2setopts.c`, `src/tool_getparam.c`, `src/tool_progress.c`, `src/tool_writeout.c`, `src/tool_urlglob.c`, `src/var.c`, `src/tool_parsecfg.c`, etc.).
  - **92 non-empty `lib/*.o` core `libcurl` units** (`easy.c`, `multi.c`, `http.c`, `http1.c`, `http_chunks.c`, `url.c`, `urlapi.c`, `transfer.c`, `connect.c`, `cf-socket.c`, `cfilters.c`, `bufq.c`, `mprintf.c`, `setopt.c`, `hash.c`, `llist.c`, `splay.c`, `curlx/*`, etc.).
- **98 external ELF libc / POSIX symbols** in `build/curl-profile0/src/curl` (103 total minus 5 ELF/CRT runtime hooks `__cxa_finalize`, `__gmon_start__`, `_ITM_*`, `__libc_start_main`), partitioned into 8 categories:
  1. **Allocators (5)**: `malloc`, `calloc`, `realloc`, `free`, `strdup`
  2. **Memory & String / Formatting (22)**: `memcpy`, `memmove`, `memset`, `memchr`, `memrchr`, `bcmp`, `explicit_bzero`, `strlen`, `strcmp`, `strncmp`, `strcasecmp`, `strchr`, `strrchr`, `strstr`, `strcspn`, `strspn`, `strpbrk`, `snprintf`, `strerror_r`, `strftime`, `qsort`, `setlocale`
  3. **Stdio `FILE*` (22)**: `stdin`, `stdout`, `stderr`, `fopen64`, `fdopen`, `freopen64`, `fclose`, `fread`, `fwrite`, `fgets`, `getc`, `fputc`, `fputs`, `putchar`, `puts`, `fflush`, `feof`, `ferror`, `fileno`, `fseek`, `fseeko64`, `ftell`
  4. **POSIX FD & Filesystem (17)**: `open64`, `close`, `read`, `lseek64`, `fcntl64`, `ioctl`, `fstat64`, `stat64`, `ftruncate64`, `mkdir`, `unlink`, `utimes`, `fsetxattr`, `isatty`, `tcgetattr`, `tcsetattr`
  5. **Sockets & DNS (16)**: `socket`, `connect`, `accept4`, `send`, `recv`, `poll`, `select`, `getsockopt`, `setsockopt`, `getsockname`, `getpeername`, `getaddrinfo`, `freeaddrinfo`, `getifaddrs`, `freeifaddrs`, `if_nametoindex`
  6. **Time / Random / Env / Errno (10)**: `time`, `gettimeofday`, `clock_gettime`, `gmtime_r`, `localtime_r`, `arc4random`, `getenv`, `geteuid`, `getpwuid`, `__errno_location`
  7. **Signals & Sync-DNS Alarm (5)**: `signal`, `sigaction`, `alarm`, `__sigsetjmp`, `siglongjmp`
  8. **Mutex init/destroy stubs (2)**: `pthread_mutex_init`, `pthread_mutex_destroy`

## Differential Testing & Verification Target

- **End-to-End CLI Differential Suite (`make test-curl-cli`)**: Mechanically translates all **235/235** Profile-0 `curl` C files via `oss-proof c2lean --core-json`, checks lossless JSON-to-Lean equality (`cproof check-json-eq`) and `Semantics.CliExec` vs TCB `Semantics.Exec` parity (`cproof check-cli-parity`, 47/47), and executes all **83/83** direct no-server upstream `curl/tests/data/test*` CLI tests through `src/tool_main.c:main(argc, argv)` with byte-for-byte agreement on exit code, `stdout`, and `stderr`.
- **Formal Verification Target**: Only `src/tool_main.c:main(int argc, char *argv[])` carries a public DSL contract:

```c
c_fn int main(int argc, char *argv[])
  requires argc >= 0 && posix_argv(argc, argv);
  ensures  true;
```

All internal `src/` and `lib/` specifications live solely inside `lean/Projects/Curl/Proof/` (0 TCB).

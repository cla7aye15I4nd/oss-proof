# `curl` Profile 0 Build Inventory (`http1-static-cli`)

Measured directly from pinned upstream `curl` commit `a5b460f3b7256f208ecdaa696fe5376b6e1f3de6` (`8.23.1-DEV`) compiled with Clang on Linux x86-64.

## Build Configuration

- Static `libcurl` + real `curl` CLI executable (`-DBUILD_STATIC_LIBS=ON -DBUILD_CURL_EXE=ON`).
- Single-threaded synchronous DNS (`-DENABLE_THREADED_RESOLVER=OFF -DENABLE_ARES=OFF`).
- HTTP/1.1 core only (`Protocols: http ipfs ipns`, `Features: IPv6 Largefile threadsafe UnixSockets`), zero third-party non-libc libraries (TLS/zlib/zstd/brotli/SSH/LDAP/FTP/HTTP2/HTTP3/libpsl/libidn2 disabled).

## Measured Footprint

- **132 non-empty object files** (out of all compiled `.c` files):
  - **38 `src/*.c` CLI frontend units** (including `src/tool_main.c`, `src/tool_operate.c`, `src/config2setopts.c`, `src/tool_getparam.c`, `src/tool_progress.c`, `src/tool_writeout.c`, `src/tool_urlglob.c`, `src/var.c`, `src/tool_formparse.c`, etc.).
  - **94 `lib/*.c` core `libcurl` units** (`easy.c`, `multi.c`, `http.c`, `http1.c`, `http_chunks.c`, `url.c`, `urlapi.c`, `transfer.c`, `connect.c`, `cf-socket.c`, `cfilters.c`, `bufq.c`, `mprintf.c`, `setopt.c`, `hash.c`, `llist.c`, `curlx/*`, etc.).
- **98 external libc / POSIX symbols** (excluding 5 ELF/CRT runtime hooks `__cxa_finalize`, `__gmon_start__`, `_ITM_*`, `__libc_start_main`), partitioned into 8 categories:
  1. **Allocators (5)**: `malloc`, `calloc`, `realloc`, `free`, `strdup`
  2. **Memory & String / Formatting (22)**: `memcpy`, `memmove`, `memset`, `memchr`, `memrchr`, `bcmp`, `explicit_bzero`, `strlen`, `strcmp`, `strncmp`, `strcasecmp`, `strchr`, `strrchr`, `strstr`, `strcspn`, `strspn`, `strpbrk`, `snprintf`, `strerror_r`, `strftime`, `qsort`, `setlocale`
  3. **Stdio `FILE*` (22)**: `stdin`, `stdout`, `stderr`, `fopen64`, `fdopen`, `freopen64`, `fclose`, `fread`, `fwrite`, `fgets`, `getc`, `fputc`, `fputs`, `putchar`, `puts`, `fflush`, `feof`, `ferror`, `fileno`, `fseek`, `fseeko64`, `ftell`
  4. **POSIX FD & Filesystem (17)**: `open64`, `close`, `read`, `lseek64`, `fcntl64`, `ioctl`, `fstat64`, `stat64`, `ftruncate64`, `mkdir`, `unlink`, `utimes`, `fsetxattr`, `isatty`, `tcgetattr`, `tcsetattr`
  5. **Sockets & DNS (16)**: `socket`, `connect`, `accept4`, `send`, `recv`, `poll`, `select`, `getsockopt`, `setsockopt`, `getsockname`, `getpeername`, `getaddrinfo`, `freeaddrinfo`, `getifaddrs`, `freeifaddrs`, `if_nametoindex`
  6. **Time / Random / Env / Errno (10)**: `time`, `gettimeofday`, `clock_gettime`, `gmtime_r`, `localtime_r`, `arc4random`, `getenv`, `geteuid`, `getpwuid`, `__errno_location`
  7. **Signals & Sync-DNS Alarm (5)**: `signal`, `sigaction`, `alarm`, `__sigsetjmp`, `siglongjmp`
  8. **Mutex init/destroy stubs (2)**: `pthread_mutex_init`, `pthread_mutex_destroy`

## Verification Target

Only `src/tool_main.c:main(int argc, char *argv[])` carries a public DSL contract:

```c
c_fn int main(int argc, char *argv[])
  requires argc >= 0 && posix_argv(argc, argv);
  ensures  true;
```

All internal `src/` and `lib/` specifications live solely inside `Curl/Proof/` (0 TCB).

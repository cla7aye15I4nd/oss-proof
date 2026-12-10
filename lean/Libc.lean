import Libc.Common
import Libc.Alloc
import Libc.AllocExt
import Libc.MemStr
import Libc.PosixFd
import Libc.PosixFs
import Libc.PosixNet
import Libc.PosixSys
import Libc.Builtins

/-!
# Composed C11 / POSIX / Linux Syscall External-Call Model (`Libc`)

`Libc.call` is the slimmed executable TCB of core allocators, hot memory/string primitives, C11
atomics/builtins, and thin Linux x86-64 kernel syscalls. User-space libc algorithms (`stdio`,
`vfprintf`/`vfscanf`, `stdlib`, `string`, `ctype`, `time`, `<math.h>`, `regex`, `glob`, `pthread`,
`iconv`, `locale`, `gethostby*`, `getservby*`, `mkstemp`, `atexit`/`exit`, etc.) run via compiled
`Musl` on `Semantics.step` (0 TCB).
-/

namespace Libc

open Core Semantics

/-- Full `fcntl` dispatch preserving the refined 2-arg `F_GETFD` branch in `Libc.PosixFd.fcntl`. -/
def fcntlFull (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 cmd] => if cmd.toNat = posixFGetfd.toNat then fcntl o args m os else fcntlExt o args m os
  | _ => fcntlExt o args m os

/-- Full `signal` dispatch preserving the refined `SIG_IGN` branch in `Libc.PosixFd.signal`. -/
def signalFull (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .fnPtr sym _] => if sym = ⟨some "__posix__", "SIG_IGN"⟩ then signal o args m os else signalExt args m os
  | _ => signalExt args m os

/-- The slimmed C11/POSIX/Linux external-call model. -/
def call : ExtFn := fun o fn args m os =>
  match fn with
  -- Heap & memory management
  | "malloc" => malloc o args m os
  | "calloc" => calloc o args m os
  | "free" => free args m os
  | "realloc" => realloc o args m os
  | "posix_memalign" => posixMemalign o args m os
  | "aligned_alloc" => alignedAlloc o args m os
  | "mmap" => mmap o args m os
  | "munmap" => munmap args m os
  | "mprotect" => mprotect args m os
  | "madvise" => madvise args m os
  | "mlock" => mlock args m os
  -- Hot memory & string primitives
  | "memcpy" | "__builtin_memcpy" => memcpy args m os
  | "memmove" | "__builtin_memmove" => memmove args m os
  | "memset" | "__builtin_memset" => memset args m os
  | "memcmp" => memcmp o args m os
  | "strlen" => strlen args m os
  | "strcmp" => strcmp o args m os
  | "strncmp" => strncmp o args m os
  | "strchr" => strchr args m os
  | "strcspn" => strcspn args m os
  | "strpbrk" => strpbrk args m os
  -- POSIX file descriptors, filesystem, directories & tty
  | "open" | "open64" => «open» o args m os
  | "close" => close o args m os
  | "read" => read o args m os
  | "write" => write o args m os
  | "pread" => pread o args m os
  | "pwrite" => pwrite o args m os
  | "lseek" | "lseek64" => lseek o args m os
  | "ftruncate" | "ftruncate64" => ftruncate o args m os
  | "fsync" => fsync o args m os
  | "sync" => sync args m os
  | "dup" => dup o args m os
  | "dup2" => dup2 o args m os
  | "pipe2" => pipe2 o args m os
  | "fcntl" => fcntlFull o args m os
  | "fcntl64" => fcntlExt o args m os
  | "flock" => flock o args m os
  | "ioctl" => ioctl o args m os
  | "fsetxattr" => fsetxattr o args m os
  | "stat" | "stat64" => stat o args m os
  | "lstat" => lstat o args m os
  | "fstat" | "fstat64" => fstat o args m os
  | "access" => access o args m os
  | "faccessat" => faccessat o args m os
  | "chmod" => chmod o args m os
  | "fchmod" => fchmod o args m os
  | "unlink" => unlink o args m os
  | "rmdir" => rmdir o args m os
  | "chdir" => chdir o args m os
  | "mkdir" => mkdir o args m os
  | "link" => link o args m os
  | "rename" => rename o args m os
  | "getcwd" => getcwd o args m os
  | "realpath" => realpath o args m os
  | "readlink" => readlink o args m os
  | "utime" => utime o args m os
  | "utimes" => utimes o args m os
  | "futimens" => futimens o args m os
  | "umask" => umask args m os
  | "opendir" => opendir o args m os
  | "readdir" | "readdir64" => readdir args m os
  | "closedir" => closedir args m os
  | "isatty" => isatty o args m os
  | "tcgetattr" => tcgetattr o args m os
  | "tcsetattr" => tcsetattr o args m os
  | "eventfd" => eventfd o args m os
  | "inotify_init1" => inotify_init1 o args m os
  | "inotify_add_watch" => inotify_add_watch o args m os
  -- Sockets, polling & DNS syscalls
  | "socket" => socket o args m os
  | "socketpair" => socketpair o args m os
  | "bind" => sockBind o args m os
  | "connect" => connect o args m os
  | "listen" => listen o args m os
  | "shutdown" => shutdown o args m os
  | "accept" => accept o args m os
  | "accept4" => accept4 o args m os
  | "sendto" => sendto o args m os
  | "recvfrom" => recvfrom o args m os
  | "sendmsg" => sendmsg o args m os
  | "sendmmsg" => sendmmsg o args m os
  | "recvmsg" => recvmsg o args m os
  | "recvmmsg" => recvmmsg o args m os
  | "getsockopt" => getsockopt o args m os
  | "setsockopt" => setsockopt o args m os
  | "getsockname" => getsockname o args m os
  | "getpeername" => getpeername o args m os
  | "poll" => poll o args m os
  | "ppoll" => ppoll o args m os
  | "select" => select o args m os
  | "pselect" => pselect o args m os
  | "epoll_create1" => epollCreate1 o args m os
  | "epoll_ctl" => epollCtl o args m os
  | "epoll_wait" => epollWait o args m os
  | "epoll_pwait" => epollPwait o args m os
  | "getaddrinfo" => getaddrinfo o args m os
  | "freeaddrinfo" => freeaddrinfo args m os
  | "getnameinfo" => getnameinfo o args m os
  | "getifaddrs" => getifaddrs o args m os
  | "freeifaddrs" => freeifaddrs args m os
  | "if_nametoindex" => ifNametoindex o args m os
  | "if_indextoname" => ifIndextoname o args m os
  | "gethostname" => gethostname o args m os
  | "__res_ninit" => resNinit o args m os
  | "__res_nclose" => resNclose args m os
  | "res_nsearch" | "res_nquery" => resNsearch o args m os
  -- System, clock, env, user/rlimit, randomness & signals
  | "__errno_location" => errnoLocation args m os
  | "clock_gettime" => clockGettime o args m os
  | "nanosleep" => nanosleep args m os
  | "getenv" => getenv o args m os
  | "setenv" => setenv o args m os
  | "unsetenv" => unsetenv args m os
  | "getpid" | "getppid" => getPosixId true o args m os
  | "getuid" | "geteuid" | "getgid" | "getegid" => getPosixId false o args m os
  | "getpwuid_r" => getpwuidR o args m os
  | "getpwnam_r" => getpwnamR o args m os
  | "sysconf" => sysconf o args m os
  | "uname" => uname o args m os
  | "getrlimit" => getrlimit o args m os
  | "setrlimit" => setrlimit o args m os
  | "syscall" => linuxSyscall o args m os
  | "getrandom" => getrandom o args m os
  | "exit" | "_exit" | "_Exit" => match args with | [.int .i32 c] => .exit c.toInt m os | _ => .ub
  | "abort" => match args with | [] => .exit abortStatus m os | _ => .ub
  | "signal" => signalFull o args m os
  | "__sigsetjmp" | "setjmp" | "_setjmp" => sigsetjmp args m os
  | "sigaction" => sigaction args m os
  | "sigprocmask" => sigprocmask args m os
  | "kill" => kill args m os
  | "alarm" => alarm o args m os
  -- C11 atomics & compiler builtins
  | "__c11_atomic_init" => atomicInit args m os
  | "__c11_atomic_load" => atomicLoadExt args m os
  | "__c11_atomic_store" => atomicStore args m os
  | "__c11_atomic_exchange" => atomicExchange args m os
  | "__c11_atomic_compare_exchange_strong" | "__c11_atomic_compare_exchange_weak" => atomicCmpXchg args m os
  | "__c11_atomic_fetch_add" => atomicFetch (· + ·) args m os
  | "__c11_atomic_fetch_sub" => atomicFetch (· - ·) args m os
  | "__builtin_ctz" | "__builtin_clz" => bitscan fn .u32 args m os
  | "__builtin_ctzl" | "__builtin_ctzll" | "__builtin_clzl" | "__builtin_clzll" => bitscan fn .u64 args m os
  | "__builtin_popcount" => popcount32 args m os
  | "__builtin_popcountl" | "__builtin_popcountll" => popcountl args m os
  | "__builtin_bswap16" => bswap16 args m os
  | "__builtin_bswap32" => bswap32 args m os
  | "__builtin_bswap64" => bswap64 args m os
  | "__builtin_add_overflow" | "__builtin_sub_overflow" | "__builtin_mul_overflow" => arithOverflow fn args m os
  | "__builtin_expect" => expect args m os
  | "__builtin_prefetch" => .ok .void m os
  | "__builtin_constant_p" => constantP o args m os
  | _ => .ub

end Libc

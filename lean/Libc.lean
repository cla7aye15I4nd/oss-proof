import Libc.Common
import Libc.Alloc
import Libc.AllocExt
import Libc.MemStr
import Libc.StringExt
import Libc.Format
import Libc.PosixFd
import Libc.Stdio
import Libc.PosixFs
import Libc.PosixNet
import Libc.PosixSys
import Libc.Builtins

/-!
# Composed C11 / POSIX / glibc External-Call Model (`Libc`)

`Libc.call` is the executable model of every external function the semantics knows, and the
`Semantics.ExtFn` that safety theorems and test runs both instantiate. A call to any other name,
or with arguments of the wrong shape, is undefined behaviour.
-/

namespace Libc

open Core Semantics

/-- Full `fcntl` dispatch preserving the refined 2-arg `F_GETFD` branch in `Libc.PosixFd.fcntl`. -/
def fcntlFull (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .int .i32 cmd] =>
    if cmd.toNat = posixFGetfd.toNat then fcntl o args m os
    else fcntlExt o args m os
  | _ => fcntlExt o args m os

/-- Full `signal` dispatch preserving the refined `SIG_IGN` branch in `Libc.PosixFd.signal`. -/
def signalFull (o : Oracle) (args : List Val) (m : Mem) (os : OSState) : ExtOutcome :=
  match args with
  | [.int .i32 _, .fnPtr sym _] =>
    if sym = ⟨some "__posix__", "SIG_IGN"⟩ then signal o args m os
    else signalExt args m os
  | _ => signalExt args m os

/-- The C11/POSIX/glibc/builtin external-call model. -/
def call : ExtFn := fun o fn args m os =>
  match fn with
  -- Heap & memory management
  | "malloc" => malloc o args m os
  | "calloc" => calloc o args m os
  | "free" => free args m os
  | "realloc" => realloc o args m os
  | "reallocarray" => reallocarray o args m os
  | "posix_memalign" => posixMemalign o args m os
  | "aligned_alloc" => alignedAlloc o args m os
  | "mmap" => mmap o args m os
  | "munmap" => munmap args m os
  | "mprotect" => mprotect args m os
  | "madvise" => madvise args m os
  | "mlock" => mlock args m os
  | "explicit_bzero" => explicitBzero args m os
  | "bzero" => bzero args m os
  -- Memory & string operations
  | "memcpy" | "__builtin_memcpy" => memcpy args m os
  | "memmove" | "__builtin_memmove" => memmove args m os
  | "memset" | "__builtin_memset" => memset args m os
  | "memcmp" => memcmp o args m os
  | "bcmp" => bcmp o args m os
  | "bcopy" => bcopy args m os
  | "memchr" => memchr args m os
  | "memrchr" => memrchr args m os
  | "memmem" => memmem args m os
  | "strlen" => strlen args m os
  | "strnlen" => strnlen args m os
  | "wcslen" => wcslen args m os
  | "strcmp" => strcmp o args m os
  | "strncmp" => strncmp o args m os
  | "strcasecmp" => strcasecmp o args m os
  | "strncasecmp" => strncasecmp o args m os
  | "strverscmp" => strverscmp o args m os
  | "strcpy" => strcpy args m os
  | "strncpy" => strncpy args m os
  | "strlcpy" => strlcpy args m os
  | "strcat" => strcat args m os
  | "strncat" => strncat args m os
  | "strdup" => strdup o args m os
  | "strndup" => strndup o args m os
  | "strchr" | "index" => strchr args m os
  | "strrchr" | "rindex" => strrchr args m os
  | "strchrnul" => strchrnul args m os
  | "strstr" => strstr args m os
  | "strspn" => strspn args m os
  | "strcspn" => strcspn args m os
  | "strpbrk" => strpbrk args m os
  | "strtok_r" => strtokR args m os
  | "__xpg_basename" => xpgBasename o args m os
  -- Numeric parsers
  | "strtol" | "__isoc23_strtol" => strtol args m os
  | "strtoll" => strtoll args m os
  | "strtoul" | "__isoc23_strtoul" => strtoul args m os
  | "strtoull" => strtoull args m os
  | "atoi" => atoi args m os
  | "atol" => atol args m os
  | "atoll" => atoll args m os
  | "strtod" => strtod args m os
  | "strtof" => strtof args m os
  -- glibc <ctype.h> tables & functions
  | "__ctype_b_loc" => ctypeBLoc o args m os
  | "__ctype_tolower_loc" => ctypeTolowerLoc o args m os
  | "__ctype_toupper_loc" => ctypeToupperLoc o args m os
  | "isalnum" => isalnum args m os
  | "isalpha" => isalpha args m os
  | "isdigit" => isdigit args m os
  | "isxdigit" => isxdigit args m os
  | "isspace" => isspace args m os
  | "isupper" => isupper args m os
  | "islower" => islower args m os
  | "isprint" => isprint args m os
  | "iscntrl" => iscntrl args m os
  | "ispunct" => ispunct args m os
  | "isgraph" => isgraph args m os
  | "isblank" => isblank args m os
  | "tolower" => tolower args m os
  | "toupper" => toupper args m os
  -- C-callback sorting, binary search & pattern matching
  | "qsort" => qsort args m os
  | "bsearch" => bsearch args m os
  | "fnmatch" => fnmatch args m os
  | "regcomp" => regcomp args m os
  | "regexec" => regexec args m os
  | "regfree" => regfree args m os
  | "regerror" => regerror args m os
  | "glob" => glob o args m os
  | "globfree" => globfree args m os
  -- Real pure-Lean printf / scanf / error formatting
  | "snprintf" => snprintfReal args m os
  | "vsnprintf" => vsnprintfReal args m os
  | "sprintf" => sprintfReal args m os
  | "vsprintf" => vsprintfReal args m os
  | "asprintf" => asprintfReal o args m os
  | "vasprintf" => vasprintfReal o args m os
  | "printf" => printfReal args m os
  | "vprintf" => vprintfReal args m os
  | "fprintf" => fprintfReal args m os
  | "vfprintf" => vfprintfReal args m os
  | "sscanf" | "__isoc99_sscanf" => sscanfReal args m os
  | "vsscanf" => vsscanfReal args m os
  | "strerror" => strerror o args m os
  | "strerror_r" => strerrorR args m os
  | "__xpg_strerror_r" => xpgStrerrorR args m os
  | "gai_strerror" => gaiStrerror o args m os
  -- C11 / POSIX <stdio.h>
  | "fopen" | "fopen64" => fopen o args m os
  | "fdopen" => fdopen o args m os
  | "freopen" | "freopen64" => freopen o args m os
  | "fmemopen" => fmemopen o args m os
  | "fclose" => fclose o args m os
  | "fread" => fread o args m os
  | "fwrite" => fwrite o args m os
  | "fputs" => fputs o args m os
  | "fputc" => fputc o args m os
  | "putc" => putc o args m os
  | "putchar" => putchar o args m os
  | "puts" => puts o args m os
  | "fgets" => fgets o args m os
  | "fgetc" => fgetc o args m os
  | "getc" => getc o args m os
  | "ungetc" => ungetc args m os
  | "fseek" => fseek o args m os
  | "fseeko" => fseeko o args m os
  | "fseeko64" => fseeko64 o args m os
  | "ftell" => ftell o args m os
  | "ftello" => ftello o args m os
  | "rewind" => rewind args m os
  | "fflush" => fflush o args m os
  | "feof" => feof args m os
  | "ferror" => ferror args m os
  | "clearerr" => clearerr args m os
  | "fileno" => fileno args m os
  | "setvbuf" => setvbuf o args m os
  | "setbuf" => setbuf args m os
  | "getline" => getline o args m os
  | "getdelim" => getdelim o args m os
  | "perror" => perror args m os
  | "tmpfile" => tmpfile o args m os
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
  | "pipe" => pipe o args m os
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
  | "mkstemp" => mkstemp o args m os
  | "opendir" => opendir o args m os
  | "readdir" | "readdir64" => readdir args m os
  | "closedir" => closedir args m os
  | "isatty" => isatty o args m os
  | "tcgetattr" => tcgetattr o args m os
  | "tcsetattr" => tcsetattr o args m os
  | "eventfd" => eventfd o args m os
  | "inotify_init1" => inotify_init1 o args m os
  | "inotify_add_watch" => inotify_add_watch o args m os
  -- Sockets, polling, IP & DNS
  | "htons" => htons args m os
  | "ntohs" => ntohs args m os
  | "htonl" => htonl args m os
  | "ntohl" => ntohl args m os
  | "inet_pton" => inetPton args m os
  | "inet_ntop" => inetNtop args m os
  | "inet_aton" => inetAton args m os
  | "inet_addr" => inetAddr args m os
  | "inet_ntoa" => inetNtoa o args m os
  | "socket" => socket o args m os
  | "socketpair" => socketpair o args m os
  | "bind" => sockBind o args m os
  | "connect" => connect o args m os
  | "listen" => listen o args m os
  | "shutdown" => shutdown o args m os
  | "accept" => accept o args m os
  | "accept4" => accept4 o args m os
  | "send" => send o args m os
  | "sendto" => sendto o args m os
  | "recv" => recv o args m os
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
  | "epoll_create" => epollCreate o args m os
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
  | "gethostbyname" => gethostbyname o args m os
  | "gethostbyaddr" => gethostbyaddr o args m os
  | "gethostbyname_r" => gethostbynameR o args m os
  | "gethostbyaddr_r" => gethostbyaddrR o args m os
  | "getservbyname" => getservbyname o args m os
  | "getservbyport" => getservbyport o args m os
  | "getservbyname_r" => getservbynameR o args m os
  | "getservbyport_r" => getservbyportR o args m os
  | "__res_ninit" => resNinit o args m os
  | "__res_nclose" => resNclose args m os
  | "res_nsearch" => resNsearch o args m os
  | "res_nquery" => resNquery o args m os
  | "ns_initparse" => nsInitparse args m os
  | "ns_parserr" => nsParserr args m os
  | "ns_name_uncompress" => nsNameUncompress args m os
  -- Errno, assert, calendar time, env, process/user/sys, random, lifecycle, signals
  | "__errno_location" => errnoLocation args m os
  | "__assert_fail" => assertFail args m os
  | "time" => time o args m os
  | "gettimeofday" => gettimeofday o args m os
  | "clock_gettime" => clockGettime o args m os
  | "nanosleep" => nanosleep args m os
  | "usleep" => usleep args m os
  | "sleep" => sleep args m os
  | "gmtime_r" => gmtimeR o args m os
  | "localtime_r" => localtimeR o args m os
  | "gmtime" => gmtime o args m os
  | "localtime" => localtime o args m os
  | "timegm" => timegm o args m os
  | "mktime" => mktime o args m os
  | "ctime_r" => ctimeR args m os
  | "strftime" => strftimeReal args m os
  | "strptime" => strptimeReal args m os
  | "getenv" => getenv o args m os
  | "secure_getenv" => secureGetenv o args m os
  | "setenv" => setenv o args m os
  | "unsetenv" => unsetenv args m os
  | "putenv" => putenv o args m os
  | "getpid" => getpid o args m os
  | "getppid" => getppid o args m os
  | "getuid" => getuid o args m os
  | "geteuid" => geteuid o args m os
  | "getgid" => getgid o args m os
  | "getegid" => getegid o args m os
  | "getpwuid" => getpwuid o args m os
  | "getpwuid_r" => getpwuidR o args m os
  | "getpwnam" => getpwnam o args m os
  | "getpwnam_r" => getpwnamR o args m os
  | "sysconf" => sysconf o args m os
  | "uname" => uname o args m os
  | "getrlimit" => getrlimit o args m os
  | "setrlimit" => setrlimit o args m os
  | "syscall" => linuxSyscall o args m os
  | "getrandom" => getrandom o args m os
  | "getentropy" => getentropy o args m os
  | "arc4random" => arc4random o args m os
  | "arc4random_buf" => arc4randomBuf o args m os
  | "srand" => srand args m os
  | "srandom" => srandom args m os
  | "rand" => rand args m os
  | "random" => random args m os
  | "atexit" => atexit args m os
  | "at_quick_exit" => atQuickExit args m os
  | "quick_exit" => quickExit args m os
  | "exit" => match args with | [.int .i32 c] => runExitWithAtExit c.toInt m os | _ => .ub
  | "_exit" | "_Exit" => match args with | [.int .i32 c] => .exit c.toInt m os | _ => .ub
  | "abort" => match args with | [] => .exit abortStatus m os | _ => .ub
  | "signal" => signalFull o args m os
  | "__sigsetjmp" | "setjmp" | "_setjmp" => sigsetjmp args m os
  | "sigaction" => sigaction args m os
  | "sigemptyset" => sigemptyset args m os
  | "sigaddset" => sigaddset args m os
  | "sigprocmask" => sigprocmask args m os
  | "raise" => raise args m os
  | "kill" => kill args m os
  | "alarm" => alarm args m os
  -- Single-threaded POSIX pthread_*
  | "pthread_once" => pthreadOnce args m os
  | "pthread_key_create" => pthreadKeyCreate args m os
  | "pthread_key_delete" => pthreadKeyDelete args m os
  | "pthread_setspecific" => pthreadSetspecific args m os
  | "pthread_getspecific" => pthreadGetspecific args m os
  | "pthread_mutexattr_init" => pthreadMutexattrInit args m os
  | "pthread_mutexattr_destroy" => pthreadMutexattrDestroy args m os
  | "pthread_mutexattr_settype" => pthreadMutexattrSettype args m os
  | "pthread_mutex_init" => pthreadMutexInit args m os
  | "pthread_mutex_destroy" => pthreadMutexDestroy args m os
  | "pthread_mutex_lock" => pthreadMutexLock args m os
  | "pthread_mutex_trylock" => pthreadMutexTrylock args m os
  | "pthread_mutex_unlock" => pthreadMutexUnlock args m os
  | "pthread_rwlock_init" => pthreadRwlockInit args m os
  | "pthread_rwlock_destroy" => pthreadRwlockDestroy args m os
  | "pthread_rwlock_rdlock" => pthreadRwlockRdlock args m os
  | "pthread_rwlock_tryrdlock" => pthreadRwlockTryrdlock args m os
  | "pthread_rwlock_wrlock" => pthreadRwlockWrlock args m os
  | "pthread_rwlock_trywrlock" => pthreadRwlockTrywrlock args m os
  | "pthread_rwlock_unlock" => pthreadRwlockUnlock args m os
  | "pthread_cond_init" => pthreadCondInit args m os
  | "pthread_cond_destroy" => pthreadCondDestroy args m os
  | "pthread_cond_signal" => pthreadCondSignal args m os
  | "pthread_cond_broadcast" => pthreadCondBroadcast args m os
  | "pthread_cond_wait" => pthreadCondWait args m os
  | "pthread_cond_timedwait" => pthreadCondTimedwait args m os
  | "pthread_attr_init" => pthreadAttrInit args m os
  | "pthread_attr_destroy" => pthreadAttrDestroy args m os
  | "pthread_attr_setdetachstate" => pthreadAttrSetdetachstate args m os
  | "pthread_attr_setguardsize" => pthreadAttrSetguardsize args m os
  | "pthread_attr_setstacksize" => pthreadAttrSetstacksize args m os
  | "pthread_self" => pthreadSelf args m os
  | "pthread_create" => pthreadCreate args m os
  | "pthread_detach" => pthreadDetach args m os
  | "pthread_join" => pthreadJoin args m os
  | "pthread_kill" => pthreadKill args m os
  | "pthread_exit" => pthreadExit args m os
  | "pthread_getconcurrency" => pthreadGetconcurrency args m os
  | "pthread_setconcurrency" => pthreadSetconcurrency args m os
  | "sched_yield" => schedYield args m os
  -- Iconv, locale, dynamic loader, zstd trace & math
  | "iconv_open" => iconvOpen o args m os
  | "iconv" => iconv args m os
  | "iconv_close" => iconvClose args m os
  | "setlocale" => setlocale o args m os
  | "nl_langinfo" => nlLanginfo o args m os
  | "localeconv" => localeconv o args m os
  | "gettext" => gettext args m os
  | "dgettext" => dgettext args m os
  | "bindtextdomain" => bindtextdomain args m os
  | "dlopen" => dlopen args m os
  | "dlsym" => dlsym args m os
  | "dlclose" => dlclose args m os
  | "dladdr" => dladdr args m os
  | "dlerror" => dlerror o args m os
  | "ZSTD_trace_decompress_begin" => zstdTraceBegin args m os
  | "ZSTD_trace_decompress_end" => zstdTraceEnd args m os
  | "fabs" => fabs args m os
  | "floor" => floor args m os
  | "ceil" => ceil args m os
  | "sqrt" => sqrt args m os
  | "pow" => pow args m os
  | "exp" => exp args m os
  | "log" => log args m os
  | "ldexp" => ldexp args m os
  | "frexp" => frexp args m os
  | "modf" => modf args m os
  | "isnan" => isnan args m os
  | "isinf" => isinf args m os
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

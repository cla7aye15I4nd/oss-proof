import Libc.Common
import Libc.Alloc
import Libc.MemStr
import Libc.PosixFd
import Libc.Builtins

/-!
# Composed C11 / POSIX External-Call Model (`Libc`)

`Libc.call` is the executable model of every external function the semantics knows, and the
`Semantics.ExtFn` that safety theorems and test runs both instantiate. A call to any other name,
or with arguments of the wrong shape, is undefined behaviour. `exit`, `_exit`, `_Exit` and `abort`
end the program (`ExtOutcome.exit`); `atexit` handlers and stream flushing are not modelled.
-/

namespace Libc

open Core Semantics

/-- The C11/POSIX/builtin external-call model. -/
def call : ExtFn := fun o fn args m os =>
  match fn with
  | "malloc" => malloc o args m os
  | "calloc" => calloc o args m os
  | "free" => free args m os
  | "realloc" => realloc o args m os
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
  | "snprintf" => snprintf o args m os
  | "strftime" => strftime o args m os
  | "close" => close o args m os
  | "open" => «open» o args m os
  | "read" => read o args m os
  | "fcntl" => fcntl o args m os
  | "signal" => signal o args m os
  | "exit" | "_exit" | "_Exit" => match args with | [.int .i32 c] => .exit c.toInt | _ => .ub
  | "abort" => match args with | [] => .exit abortStatus | _ => .ub
  | "__c11_atomic_init" => atomicInit args m os
  | "__c11_atomic_load" => atomicLoad args m os
  | "__c11_atomic_fetch_add" => atomicFetch (· + ·) args m os
  | "__c11_atomic_fetch_sub" => atomicFetch (· - ·) args m os
  | "__builtin_ctz" | "__builtin_clz" => bitscan fn .u32 args m os
  | "__builtin_ctzl" | "__builtin_ctzll" | "__builtin_clzl" | "__builtin_clzll" => bitscan fn .u64 args m os
  | "__builtin_popcountl" => popcountl args m os
  | "__builtin_bswap64" => bswap64 args m os
  | "__builtin_add_overflow" | "__builtin_sub_overflow" | "__builtin_mul_overflow" => arithOverflow fn args m os
  | "__builtin_expect" => expect args m os
  | "__builtin_prefetch" => .ok .void m os
  | "__builtin_constant_p" => constantP o args m os
  | _ => .ub

end Libc

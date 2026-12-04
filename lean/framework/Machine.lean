import Machine.Int
import Machine.Mem
import Machine.Libc

/-!
# The Machine (`Machine`)

What every language and every proof engine here shares: fixed-width integers, memory as blocks
of bytes, values, and the world outside the program (the OS state and the libc/POSIX functions a
program may call). It knows nothing about C syntax, about any project, or about how things are
proved.
-/

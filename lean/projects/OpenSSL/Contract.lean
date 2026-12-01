import C99.Spec

namespace OpenSSL.Spec

open C99 Machine C99.Spec

/-- The AES configuration string returned by `AES_options` in the default x86-64 build. -/
def AesOptionsString : String := "aes(partial)"

/-- A read-only global NUL-terminated C string containing exactly `s`. -/
def ConstCString (m : Mem) (s : String) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = s.utf8ByteSize + 1 ∧
    (∀ i, i < s.utf8ByteSize + 1 → blk.bytes i = .byte ((s.toUTF8[i]?).getD 0)) ∧
    blk.bytes s.utf8ByteSize = .byte 0

/-- `AES_options()` returns the read-only global C string `"aes(partial)"`. -/
def AesOptionsResult (m : Mem) (ret : Val) : Prop :=
  ConstCString m AesOptionsString ret

end OpenSSL.Spec

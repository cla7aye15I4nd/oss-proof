import C99.Spec

namespace Libssh2.Spec

open C99 Machine C99.Spec

/-- The version string returned by `libssh2_version` for v1.11.2_DEV. -/
def VersionString : String := "1.11.2_DEV"

/-- The build-options string for the OpenSSL static build (`-DLIBSSH2_NO_MLKEM`). -/
def BuildOptionsString : String :=
  "crypto:OpenSSL MD5:off MD5-PEM:off RIPEMD160:off DSA:off RSA:on RSA-SHA1:off ECDSA:on ED25519:on ML-KEM:off AES-GCM:on AES-CTR:on AES-CBC:on BLOWFISH:off RC4:off CAST:off 3DES:off KEX-SHA1:off MAC-SHA1:off deprecated-APIs:on zlib:off agent:Unix debug-logging:off"

/-- A read-only global NUL-terminated C string containing exactly `s`. -/
def ConstCString (m : Mem) (s : String) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = s.utf8ByteSize + 1 ∧
    (∀ i, i < s.utf8ByteSize + 1 → blk.bytes i = .byte ((s.toUTF8[i]?).getD 0)) ∧
    blk.bytes s.utf8ByteSize = .byte 0

def VersionResult (m : Mem) (req : Int32) (ret : Val) : Prop :=
  if req.toInt ≤ 0x010b01 then ConstCString m VersionString ret else ret = .null

def BuildOptionsResult (m : Mem) (ret : Val) : Prop :=
  ConstCString m BuildOptionsString ret

end Libssh2.Spec

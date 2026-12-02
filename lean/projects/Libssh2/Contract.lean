import C99.Spec

namespace Libssh2.Spec
open C99 Machine C99.Spec

def VersionString : String := "1.11.2_DEV"
def BuildOptionsString : String :=
  "crypto:OpenSSL MD5:off MD5-PEM:off RIPEMD160:off DSA:off RSA:on RSA-SHA1:off ECDSA:on ED25519:on ML-KEM:off AES-GCM:on AES-CTR:on AES-CBC:on BLOWFISH:off RC4:off CAST:off 3DES:off KEX-SHA1:off MAC-SHA1:off deprecated-APIs:on zlib:off agent:Unix debug-logging:off"

def ConstCString (m : Mem) (s : String) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧
    blk.size = s.utf8ByteSize + 1 ∧
    (∀ i, i < s.utf8ByteSize + 1 → blk.bytes i = .byte ((s.toUTF8[i]?).getD 0)) ∧
    blk.bytes s.utf8ByteSize = .byte 0

def VersionResult (m : Mem) (req : Int32) (ret : Val) : Prop :=
  if req.toInt ≤ 0x010b01 then ConstCString m VersionString ret else ret = .null
def BuildOptionsResult (m : Mem) (ret : Val) : Prop := ConstCString m BuildOptionsString ret

def isValueTy (ty : CTy) : Bool :=
  match ty.unqual with | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ => true | _ => false
def readPath? (tags : TypeEnv) (m : Mem) (p : Val) (st : String) (path : List String) : Option Val := do
  let .ptr b off := p | none
  let (foff, fty) ← memberPath? tags (.structTy st) path
  Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty

def StructObj (tags : TypeEnv) (m : Mem) (st : String) (p : Val) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (sizeofTy tags (.structTy st)) = true ∧
    Mem.isAligned blk off (alignofTy tags (.structTy st)) = true ∧
    ∀ path foff fty, memberPath? tags (.structTy st) path = some (foff, fty) →
      isValueTy fty = true → (Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty).isSome
def OptStructObj (tags : TypeEnv) (m : Mem) (st : String) (p : Val) : Prop := p = .null ∨ StructObj tags m st p
def StructRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (st : String) (p : Val) : Prop :=
  TypedCell tags m p (.structTy st) ∧ DisjointFrom p owned
def OptStructRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (st : String) (p : Val) : Prop :=
  p = .null ∨ StructRW tags owned m st p
def StructObjRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (st : String) (p : Val) : Prop :=
  StructObj tags m st p ∧ StructRW tags owned m st p
def OptStructObjRW (tags : TypeEnv) (owned : BlockSet) (m : Mem) (st : String) (p : Val) : Prop :=
  p = .null ∨ StructObjRW tags owned m st p
def ByteDisjoint (p1 : Val) (n1 : Nat) (p2 : Val) (n2 : Nat) : Prop :=
  ∀ b1 o1 b2 o2, p1 = .ptr b1 o1 → p2 = .ptr b2 o2 → b1 ≠ b2 ∨ o1.toInt + n1 ≤ o2.toInt ∨ o2.toInt + n2 ≤ o1.toInt
def OptFieldVal (tags : TypeEnv) (m : Mem) (st : String) (path : List String) (dflt : Val) (p rv : Val) : Prop :=
  (p = .null ∧ rv = dflt) ∨ (p ≠ .null ∧ readPath? tags m p st path = some rv)
def OptAbstractPost (tags : TypeEnv) (m : Mem) (p ret : Val) : Prop :=
  (p = .null ∧ ret = .null) ∨ (∃ b off, p = .ptr b off ∧ ret = .ptr b off ∧ TypedCell tags m ret (.ptr .void))
def OptSftpFile (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  p = .null ∨ (∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (sizeofTy tags (.structTy "_LIBSSH2_SFTP_HANDLE")) = true ∧
    Mem.isAligned blk off (alignofTy tags (.structTy "_LIBSSH2_SFTP_HANDLE")) = true ∧
    (readPath? tags m p "_LIBSSH2_SFTP_HANDLE" ["u", "file", "offset"]).isSome)
def OptChanWinPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (ch out : Val) : Prop :=
  OptStructObj tags m "_LIBSSH2_CHANNEL" ch ∧ OptTypedCell tags m out (.int .u64) ∧
  DisjointFrom out owned ∧ ByteDisjoint ch (sizeofTy tags (.structTy "_LIBSSH2_CHANNEL")) out 8
def BeBytes (m : Mem) (p : Val) (n : Nat) (v : Nat) : Prop :=
  ∃ (b : BlockId) (off : Int64) (bs : List UInt8), p = .ptr b off ∧ m.readBytes b off n = some (bs.map .byte) ∧
    bs.length = n ∧ bs.foldl (fun acc u => acc * 256 + u.toNat) 0 = v

end Libssh2.Spec

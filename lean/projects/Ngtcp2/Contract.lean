import C99.Spec

namespace Ngtcp2.Spec
open C99 Machine C99.Spec

/-- The three fields of the v1.26.90 public ABI, including all bytes of its C string. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "ngtcp2_info" "age" = some (.int .i32 1) ∧
  readField? tags m p "ngtcp2_info" "version_num" = some (.int .i32 0x011a5a) ∧
  ∃ b, readField? tags m p "ngtcp2_info" "version_str" = some (.ptr b 0) ∧
    m.readBytes b 0 8 = some (("1.26.90".toUTF8.data.toList ++ [0]).map MemByte.byte)

def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop :=
  if least.toInt > 0x011a5a then ret = .null else VersionInfo tags m ret

/-- The five fields of the static default allocator object (`ngtcp2_mem_default`). -/
def DefaultMemInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "ngtcp2_mem" "user_data" = some .null ∧
  readField? tags m p "ngtcp2_mem" "malloc" = some (.fnPtr "default_malloc") ∧
  readField? tags m p "ngtcp2_mem" "free" = some (.fnPtr "default_free") ∧
  readField? tags m p "ngtcp2_mem" "calloc" = some (.fnPtr "default_calloc") ∧
  readField? tags m p "ngtcp2_mem" "realloc" = some (.fnPtr "default_realloc")

/-- Struct-only member path lookup (walks named and anonymous structs, skipping unions). -/
def structPath? (tags : TypeEnv) (ty : CTy) : List String → Option (Nat × CTy)
  | [] => some (0, ty)
  | f :: rest => match ty.unqual with
    | .structTy _ | .anonStruct _ => do
      let (o, t) ← fieldLayout? tags ty f; let (o', t') ← structPath? tags t rest; return (o + o', t')
    | _ => none

/-- Arbitrary-offset aligned, in-bounds struct with all nested struct members in-bounds & aligned. -/
def StructLayout (tags : TypeEnv) (m : Mem) (p : Val) (st : String) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧
    Mem.inBounds blk off (sizeofTy tags (.structTy st)) = true ∧
    Mem.isAligned blk off (alignofTy tags (.structTy st)) = true ∧
    ∀ path foff fty, structPath? tags (.structTy st) path = some (foff, fty) →
      off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size ∧
      Mem.isAligned blk (Int64.ofInt (off.toInt + foff)) (alignofTy tags fty) = true

/-- Arbitrary-offset initialized struct (RO or RW): every scalar/pointer struct member is readable. -/
def StructValid (tags : TypeEnv) (m : Mem) (p : Val) (st : String) : Prop :=
  StructLayout tags m p st ∧ ∀ b off, p = .ptr b off →
    ∀ path foff fty, structPath? tags (.structTy st) path = some (foff, fty) →
      (fty.isIntLike || fty.isPtr) = true → (Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty).isSome

def StructWritable (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) (st : String) : Prop :=
  StructLayout tags m p st ∧ TypedCell tags m p (.structTy st) ∧ DisjointFrom p owned

def StructMutValid (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) (st : String) : Prop :=
  StructValid tags m p st ∧ TypedCell tags m p (.structTy st) ∧ DisjointFrom p owned

def BufCapValid (tags : TypeEnv) (m : Mem) (buf : Val) : Prop :=
  ∃ b blk o1 o2, readField? tags m buf "ngtcp2_buf" "end" = some (.ptr b o1) ∧
    readField? tags m buf "ngtcp2_buf" "begin" = some (.ptr b o2) ∧ m.blocks b = some blk ∧
    0 ≤ o1.toInt ∧ o1.toInt ≤ blk.size ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ blk.size

def TlsNativeHandlePost (tags : TypeEnv) (m : Mem) (conn ret : Val) : Prop :=
  ∃ b off foff fty, conn = .ptr b off ∧
    structPath? tags (.structTy "ngtcp2_conn") ["crypto", "tls_native_handle"] = some (foff, fty) ∧
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some ret

end Ngtcp2.Spec

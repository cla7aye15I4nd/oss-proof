import C99.Spec

namespace Nghttp2.Spec

open C99 Machine C99.Spec

/-- The four fields of the v1.71.90 public ABI, including all bytes of both C strings. -/
def VersionInfo (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  readField? tags m p "nghttp2_info" "age" = some (.int .i32 1) ∧
  readField? tags m p "nghttp2_info" "version_num" = some (.int .i32 0x01475a) ∧
  (∃ b, readField? tags m p "nghttp2_info" "version_str" = some (.ptr b 0) ∧
    m.readBytes b 0 8 = some (("1.71.90".toUTF8.data.toList ++ [0]).map MemByte.byte)) ∧
  (∃ b, readField? tags m p "nghttp2_info" "proto_str" = some (.ptr b 0) ∧
    m.readBytes b 0 3 = some (("h2".toUTF8.data.toList ++ [0]).map MemByte.byte))
def VersionResult (tags : TypeEnv) (m : Mem) (least : Int32) (ret : Val) : Prop :=
  if least.toInt > 0x01475a then ret = .null else VersionInfo tags m ret
def StructCell (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) (tag : String) : Prop :=
  TypedCell tags m p (.structTy tag) ∧ DisjointFrom p owned
def OutPtrCell (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  TypedCell tags m p (.ptr .void) ∧ DisjointFrom p owned
def allocWrites (m : Mem) (p : Val) : BlockSet := fun b => writes [p] b ∨ m.blocks b = none
def AllocOutPost (tags : TypeEnv) (m m' : Mem) (outPtr : Val) (tag : String) (ret : Int32) : Prop :=
  (ret.toInt = -901 ∧ (∃ b off, outPtr = .ptr b off ∧ Sem.readVal tags m' b off (.ptr .void) = some .null) ∧
    ∀ k, PtrBlock outPtr ≠ some k → m'.blocks k = m.blocks k) ∨
  (ret.toInt = 0 ∧ ∃ b blk, (∃ ob ooff, outPtr = .ptr ob ooff ∧ Sem.readVal tags m' ob ooff (.ptr .void) = some (.ptr b 0)) ∧
    m.blocks b = none ∧ m'.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw ∧
    blk.size = sizeofTy tags (.structTy tag) ∧ blk.align = 16 ∧ (∀ i < blk.size, blk.bytes i = .byte 0) ∧
    ∀ k, k ≠ b → PtrBlock outPtr ≠ some k → m'.blocks k = m.blocks k)
def FreePre (owned : BlockSet) (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ ¬ owned b ∧ m.blocks b = some blk ∧ blk.kind = .heap
def FreePost (m m' : Mem) (p : Val) : Prop :=
  (p = .null → ∀ b, m'.blocks b = m.blocks b) ∧
  ∀ b, p = .ptr b 0 → m'.blocks b = none ∧ ∀ k, k ≠ b → m'.blocks k = m.blocks k
def FieldInit (tags : TypeEnv) (m : Mem) (p : Val) (tag fld : String) : Prop :=
  (readField? tags m p tag fld).isSome
def FieldEq (tags : TypeEnv) (m : Mem) (p : Val) (tag fld : String) (v : Val) : Prop :=
  readField? tags m p tag fld = some v
def OptSetPost (tags : TypeEnv) (m m' : Mem) (p : Val) (mask : Nat) (fld : String) (v : Val) : Prop :=
  (∃ prev, readField? tags m p "nghttp2_option" "opt_set_mask" = some (.int .u32 prev) ∧
    readField? tags m' p "nghttp2_option" "opt_set_mask" = some (.int .u32 (prev ||| BitVec.ofNat IntKind.u32.bits mask))) ∧
  readField? tags m' p "nghttp2_option" fld = some v
def OptUserPre (tags : TypeEnv) (owned : BlockSet) (m : Mem) (p : Val) (ty : UInt8) : Prop :=
  ty.toNat < 10 ∨ (StructCell tags owned m p "nghttp2_option" ∧ FieldInit tags m p "nghttp2_option" "opt_set_mask" ∧
    ∃ b off foff fty, p = .ptr b off ∧ fieldLayout? tags (.structTy "nghttp2_option") "user_recv_ext_types" = some (foff, fty) ∧
      Readable m (.ptr b (Int64.ofInt (off.toInt + foff + ty.toNat / 8))) 1)
def PriSpecCell (owned : BlockSet) (m : Mem) (p : Val) (rw : Bool) : Prop :=
  ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ (rw = true → blk.perm = .rw ∧ DisjointFrom p owned) ∧
    Mem.inBounds blk off 12 = true ∧ Mem.isAligned blk off 4 = true ∧
    (Sem.readVal [] m b (Int64.ofInt (off.toInt + 4)) (.int .i32)).isSome ∧
    (rw = false → (Sem.readVal [] m b off (.int .i32)).isSome ∧ (Sem.readVal [] m b (Int64.ofInt (off.toInt + 8)) (.int .u8)).isSome)
def PriSpecWeightClamped (m' : Mem) (p : Val) : Prop :=
  ∃ b off w, p = .ptr b off ∧ Sem.readVal [] m' b (Int64.ofInt (off.toInt + 4)) (.int .i32) = some (.int .i32 w) ∧
    1 ≤ w.toInt ∧ w.toInt ≤ 256

end Nghttp2.Spec

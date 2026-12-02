import C99.Spec

namespace OpenLDAP.Spec

open C99 Machine C99.Spec

/-- 32-bit FNV-1 hash step over a sequence of bytes starting from `h`. -/
def fnv1_32 : BitVec 32 → List UInt8 → BitVec 32
  | h, [] => h
  | h, b :: bs => fnv1_32 ((h * (16777619 : BitVec 32)) ^^^ BitVec.ofNat 32 b.toNat) bs

/-- 64-bit FNV-1a hash step over a sequence of bytes starting from `h`. -/
def fnv1a_64 : BitVec 64 → List UInt8 → BitVec 64
  | h, [] => h
  | h, b :: bs =>
    let h' := h ^^^ BitVec.ofNat 64 b.toNat
    fnv1a_64 (h' + ((h' <<< 1) + (h' <<< 4) + (h' <<< 5) + (h' <<< 7) + (h' <<< 8) + (h' <<< 40))) bs

/-- `ctx->hash` is readable and holds the 32-bit value `h`. -/
def Hash32Val (tags : TypeEnv) (m : Mem) (ctx : Val) (h : BitVec 32) : Prop :=
  ∃ b off, ctx = .ptr b off ∧ Sem.readVal tags m b off (.int .u32) = some (.int .u32 h)

/-- `ctx->hash` is initialized to some 32-bit value. -/
def Hash32Init (tags : TypeEnv) (m : Mem) (ctx : Val) : Prop :=
  ∃ h, Hash32Val tags m ctx h

/-- `ctx->hash` holds the 32-bit FNV-1 offset basis `0x811c9dc5`. -/
def Hash32Offset (tags : TypeEnv) (m' : Mem) (ctx : Val) : Prop :=
  Hash32Val tags m' ctx 0x811c9dc5#32

/-- `ctx->hash` in `m'` holds `fnv1_32 h0 bs` for initial `h0` in `m` and `len` bytes at `buf`. -/
def Hash32Updated (tags : TypeEnv) (m m' : Mem) (ctx buf : Val) (len : UInt64) : Prop :=
  ∀ h0 b off blk, Hash32Val tags m ctx h0 → buf = .ptr b off → m.blocks b = some blk →
    let bs := (List.range len.toNat).map fun i =>
      match blk.bytes (off.toInt.toNat + i) with | .byte x => x | _ => 0
    Hash32Val tags m' ctx (fnv1_32 h0 bs)

/-- `digest[0..3]` in `m'` hold the 4 little-endian bytes of `ctx->hash` from `m`. -/
def Hash32Digest (tags : TypeEnv) (m m' : Mem) (digest ctx : Val) : Prop :=
  ∀ h, Hash32Val tags m ctx h →
    ∃ b off blk, digest = .ptr b off ∧ m'.blocks b = some blk ∧
      Mem.inBounds blk off 4 = true ∧
      ∀ i < 4, blk.bytes (off.toInt.toNat + i) = .byte (UInt8.ofNat ((h >>> (8 * i)).toNat % 256))

/-- `ctx->hash64` is readable and holds the 64-bit value `h`. -/
def Hash64Val (tags : TypeEnv) (m : Mem) (ctx : Val) (h : BitVec 64) : Prop :=
  ∃ b off, ctx = .ptr b off ∧ Sem.readVal tags m b off (.int .u64) = some (.int .u64 h)

/-- `ctx->hash64` is initialized to some 64-bit value. -/
def Hash64Init (tags : TypeEnv) (m : Mem) (ctx : Val) : Prop :=
  ∃ h, Hash64Val tags m ctx h

/-- `ctx->hash64` holds the 64-bit FNV-1a offset basis `0xcbf29ce484222325`. -/
def Hash64Offset (tags : TypeEnv) (m' : Mem) (ctx : Val) : Prop :=
  Hash64Val tags m' ctx 0xcbf29ce484222325#64

/-- `ctx->hash64` in `m'` holds `fnv1a_64 h0 bs` for initial `h0` in `m` and `len` bytes at `buf`. -/
def Hash64Updated (tags : TypeEnv) (m m' : Mem) (ctx buf : Val) (len : UInt64) : Prop :=
  ∀ h0 b off blk, Hash64Val tags m ctx h0 → buf = .ptr b off → m.blocks b = some blk →
    let bs := (List.range len.toNat).map fun i =>
      match blk.bytes (off.toInt.toNat + i) with | .byte x => x | _ => 0
    Hash64Val tags m' ctx (fnv1a_64 h0 bs)

/-- `digest[0..7]` in `m'` hold the 8 little-endian bytes of `ctx->hash64` from `m`. -/
def Hash64Digest (tags : TypeEnv) (m m' : Mem) (digest ctx : Val) : Prop :=
  ∀ h, Hash64Val tags m ctx h →
    ∃ b off blk, digest = .ptr b off ∧ m'.blocks b = some blk ∧
      Mem.inBounds blk off 8 = true ∧
      ∀ i < 8, blk.bytes (off.toInt.toNat + i) = .byte (UInt8.ofNat ((h >>> (8 * i)).toNat % 256))

end OpenLDAP.Spec

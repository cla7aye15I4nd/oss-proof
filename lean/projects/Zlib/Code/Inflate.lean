-- upstream-unit: zlib inflate.c
import C99.DSL.Code
import C99.DSL
import C99.Logic
import Zlib.Code.Zutil

/-!
# `inflate.c`: layouts, specs, table (`Zlib.Code.Inflate`)

What the proofs of the functions of `inflate.c` share: the layouts of `z_stream` and
`struct inflate_state`, the specs, the spec table, and what a program that links the
unit has to provide (`Linked`). The body proofs are one file per function
(`Zlib.Proofs.Inflate.StateCheck`, `ResetKeep`, `End`, `Reset`, `Reset2`, `Prime`, …), so that
each is elaborated in a process of its own: a body proof keeps hundreds of megabytes
alive until the file ends.

The specs of the public functions assume that `strm` is not null and points to a stream
object the caller owns, and (except for the two `inflateInit` functions) that
`strm->state` points to an owned state object; the null cases, in which the functions
return `Z_STREAM_ERROR`, are covered by `inflateStateCheck` alone. They also assume that
the stream's allocator and deallocator, when not null, are zlib's own (`AllocIs`,
`FreeIs`).
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof


abbrev Bytef : CTy := .typedef "Bytef" (.typedef "Byte" (.int .u8))
abbrev uInt : CTy := .typedef "uInt" (.int .u32)
abbrev uLong : CTy := .typedef "uLong" (.int .u64)
abbrev voidpf : CTy := .typedef "voidpf" (.ptr .void)
abbrev alloc_func : CTy := .typedef "alloc_func" (.fnPtr voidpf [voidpf, uInt, uInt])
abbrev free_func : CTy := .typedef "free_func" (.fnPtr .void [voidpf, voidpf])
abbrev z_streamp : CTy := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))
abbrev inflate_mode : CTy := .typedef "inflate_mode" (.int .u32)
abbrev gz_headerp : CTy := .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))
abbrev code : CTy :=
  .typedef "code" (.anonStruct [("op", .int .u8), ("bits", .int .u8), ("val", .int .u16)])

/-! ## Layouts -/

/-- `z_stream`: fourteen scalar members. -/
def zstreamL : SLayout where
  size := 112
  align := 8
  cells := [
    ("next_in", 0, .ptr Bytef), ("avail_in", 8, uInt), ("total_in", 16, uLong),
    ("next_out", 24, .ptr Bytef), ("avail_out", 32, uInt), ("total_out", 40, uLong),
    ("msg", 48, .ptr (.int .i8)), ("state", 56, .ptr (.structTy "internal_state")),
    ("zalloc", 64, alloc_func), ("zfree", 72, free_func), ("opaque", 80, voidpf),
    ("data_type", 88, .int .i32), ("adler", 96, uLong), ("reserved", 104, uLong)]

/-- `struct inflate_state` as member access sees it: every member, the three arrays
included. Computed from the tag environment (`linked_mkProg`). -/
def inflateStateT : SLayout where
  size := 8328
  align := 8
  cells := [
    ("strm", 0, z_streamp), ("mode", 8, inflate_mode), ("last", 12, .int .i32),
    ("wrap", 16, .int .i32), ("reqwrap", 20, .int .i32), ("havedict", 24, .int .i32),
    ("flags", 28, .int .i32), ("dmax", 32, .int .u32), ("check", 40, .int .u64),
    ("total", 48, .int .u64), ("head", 56, gz_headerp), ("reqbits", 64, .int .u32),
    ("wbits", 68, .int .u32), ("wsize", 72, .int .u32), ("whave", 76, .int .u32),
    ("wnext", 80, .int .u32), ("window", 88, .ptr (.int .u8)), ("hold", 96, .int .u64),
    ("bits", 104, .int .u32), ("length", 108, .int .u32), ("offset", 112, .int .u32),
    ("extra", 116, .int .u32), ("lencode", 120, .ptr (.const_ code)),
    ("distcode", 128, .ptr (.const_ code)), ("lenbits", 136, .int .u32),
    ("distbits", 140, .int .u32), ("ncode", 144, .int .u32), ("nlen", 148, .int .u32),
    ("ndist", 152, .int .u32), ("have", 156, .int .u32), ("next", 160, .ptr code),
    ("lens", 168, .array (.int .u16) (some 320)), ("work", 808, .array (.int .u16) (some 288)),
    ("codes", 1384, .array code (some 1732)), ("sane", 8312, .int .i32),
    ("back", 8316, .int .i32), ("was", 8320, .int .u32)]

/-- What a `struct inflate_state` object owns that the logic follows: its scalar members.
The three arrays (`lens`, `work`, `codes`) are part of the object but not followed yet. -/
def inflateStateL : SLayout where
  size := 8328
  align := 8
  cells := [
    ("strm", 0, z_streamp), ("mode", 8, inflate_mode), ("last", 12, .int .i32),
    ("wrap", 16, .int .i32), ("reqwrap", 20, .int .i32), ("havedict", 24, .int .i32),
    ("flags", 28, .int .i32), ("dmax", 32, .int .u32), ("check", 40, .int .u64),
    ("total", 48, .int .u64), ("head", 56, gz_headerp), ("reqbits", 64, .int .u32),
    ("wbits", 68, .int .u32), ("wsize", 72, .int .u32), ("whave", 76, .int .u32),
    ("wnext", 80, .int .u32), ("window", 88, .ptr (.int .u8)), ("hold", 96, .int .u64),
    ("bits", 104, .int .u32), ("length", 108, .int .u32), ("offset", 112, .int .u32),
    ("extra", 116, .int .u32), ("lencode", 120, .ptr (.const_ code)),
    ("distcode", 128, .ptr (.const_ code)), ("lenbits", 136, .int .u32),
    ("distbits", 140, .int .u32), ("ncode", 144, .int .u32), ("nlen", 148, .int .u32),
    ("ndist", 152, .int .u32), ("have", 156, .int .u32), ("next", 160, .ptr code),
    ("sane", 8312, .int .i32), ("back", 8316, .int .i32), ("was", 8320, .int .u32)]

/-- `gz_header`: thirteen scalar members. -/
def gzHeaderL : SLayout where
  size := 80
  align := 8
  cells := [
    ("text", 0, .int .i32), ("time", 8, uLong), ("xflags", 16, .int .i32), ("os", 20, .int .i32),
    ("extra", 24, .ptr Bytef), ("extra_len", 32, uInt), ("extra_max", 36, uInt),
    ("name", 40, .ptr Bytef), ("name_max", 48, uInt), ("comment", 56, .ptr Bytef),
    ("comm_max", 64, uInt), ("hcrc", 68, .int .i32), ("done", 72, .int .i32)]

/-! ## Specs -/

/-- The logical variables of `inflateStateCheck`: which blocks the two objects are, and
what the members it reads contain. -/
structure StreamG where
  /-- the block of `*strm` -/
  b : BlockId
  /-- the block of `*strm->state` -/
  sb : BlockId
  zalloc : Val
  zfree : Val
  state : Val
  /-- `strm->state->strm` -/
  back : Val
  /-- `strm->state->mode` -/
  mode : Val

/-- What `inflateStateCheck` may assume about its argument, and nothing more: `strm` is
null, or points to a `z_stream` that can be read and whose `state`, `zalloc` and `zfree`
are initialised; and `state` is null, or points to a `struct inflate_state` that can be
read and whose `strm` and `mode` are initialised. Both objects stay with the caller, may
be shared, and may even be the same block. -/
def StreamRO (tags : TypeEnv) (g : StreamG) (F : PMem) (strm : Val) : Prop :=
  strm = .null ∨
  (strm = .ptr g.b 0 ∧
    FObj tags F g.b zstreamL (recOf [("state", g.state), ("zalloc", g.zalloc), ("zfree", g.zfree)]) ∧
    (g.state = .null ∨
      (g.state = .ptr g.sb 0 ∧
        FObj tags F g.sb inflateStateL (recOf [("strm", g.back), ("mode", g.mode)]))))

/-- What a result of zero establishes: the stream is there, has an allocator and a
deallocator, its state is there and points back to the stream, and the state's mode is
one of the thirty-two modes `HEAD` … `SYNC`. -/
def StreamValid (g : StreamG) (strm : Val) : Prop :=
  strm = .ptr g.b 0 ∧ (∃ s, g.zalloc = .fnPtr s) ∧ (∃ s, g.zfree = .fnPtr s) ∧
  g.state = .ptr g.sb 0 ∧ g.back = .ptr g.b 0 ∧
  ∃ md : BitVec 32, g.mode = .int .u32 md ∧ 16180 ≤ md.toNat ∧ md.toNat ≤ 16211

/-- `inflateStateCheck(strm)`: owns nothing, only reads, and returns 1, or 0 for a
stream that passed every check. -/
def inflateStateCheckSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i32
  ghost := StreamG
  pre := fun _ args h => (∃ strm, args = [strm]) ∧ h = PMem.empty
  ro := fun g args F => ∃ strm, args = [strm] ∧ StreamRO tags g F strm
  post := fun g args rv h => h = PMem.empty ∧
    (rv = .int .i32 1 ∨ (rv = .int .i32 0 ∧ ∃ strm, args = [strm] ∧ StreamValid g strm))

/-- The logical variables of the functions that reset or free a stream: the two objects
and what their members contain on entry. -/
structure OwnG where
  /-- the block of `*strm` -/
  b : BlockId
  /-- the block of `*strm->state` -/
  sb : BlockId
  /-- how `*strm` was allocated -/
  kd : AllocKind
  vals : String → Option Val
  svals : String → Option Val

/-- What the stream check reads: `state` points to the state object, and the other
members it looks at are initialised. -/
abbrev Checkable (sb : BlockId) (vals svals : String → Option Val) : Prop :=
  vals "state" = some (.ptr sb 0) ∧ (∃ za, vals "zalloc" = some za) ∧
  (∃ zf, vals "zfree" = some zf) ∧ (∃ sp, svals "strm" = some sp) ∧ (∃ md, svals "mode" = some md)

/-- The invariant of `struct inflate_state` that the functions of the file keep, for a
state object in block `sb`:

* `bits`: the bit accumulator holds at most 32 bits. `inflatePrime` relies on it.
  (`inflate` itself is not verified yet; it keeps `bits` at most 32 between calls as
  well, since `hold` is filled a byte at a time up to the 32 bits a trailer needs.)
* `next`: `state->next` points into the array member `state->codes` of the same object
  (1,732 elements of four bytes at offset 1,384), or one past it. `inflateCodesUsed`
  relies on it. -/
structure StateInv (sb : BlockId) (svals : String → Option Val) : Prop where
  bits : ∃ bv : BitVec 32, svals "bits" = some (.int .u32 bv) ∧ bv.toNat ≤ 32
  next : ∃ k : Nat, k ≤ 1732 ∧ svals "next" = some (.ptr sb (Int64.ofInt (1384 + 4 * (k : Int))))

theorem StateInv.of_eq {sb : BlockId} {a b : String → Option Val} (h : StateInv sb a)
    (he : b "bits" = a "bits") (hn : b "next" = a "next") : StateInv sb b := by
  obtain ⟨bv, hb, hle⟩ := h.bits
  obtain ⟨k, hk, hnx⟩ := h.next
  exact ⟨⟨bv, he.trans hb, hle⟩, ⟨k, hk, hn.trans hnx⟩⟩

/-- The invariant after an assignment to `bits` that keeps it at most 32. -/
theorem StateInv.set_bits {sb : BlockId} {a b : String → Option Val} (h : StateInv sb a)
    (hb : ∃ bv : BitVec 32, b "bits" = some (.int .u32 bv) ∧ bv.toNat ≤ 32)
    (hn : b "next" = a "next") : StateInv sb b := by
  obtain ⟨k, hk, hnx⟩ := h.next
  exact ⟨hb, ⟨k, hk, hn.trans hnx⟩⟩

/-- `inflateResetKeep(strm)`: owns the stream and its state (a heap object), both of
which pass or fail the stream check; `state->wrap` is initialised. Both come back, still
checkable, with the deallocator and the window pointer as they were. -/
def inflateResetKeepSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧
    (∃ w : BitVec 32, g.svals "wrap" = some (.int .i32 w)) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ vals' svals',
      sepList [sobj tags g.kd g.b zstreamL vals', sobj tags .heap g.sb inflateStateL svals'] h ∧
      Checkable g.sb vals' svals' ∧ vals' "zfree" = g.vals "zfree" ∧
      vals' "opaque" = g.vals "opaque" ∧ svals' "window" = g.svals "window" ∧
      StaysInit g.vals vals' ∧ StaysInit g.svals svals' ∧
      (StateInv g.sb g.svals → StateInv g.sb svals') ∧ (rv = .int .i32 0 → StateInv g.sb svals') ∧
      vals' "zalloc" = g.vals "zalloc"

/-- A pointer that is null, or points to a heap block whose holder owns it: what a
deallocator accepts. As an atom it is what `state->window` stands for. -/
def ownedOrNull (v : Val) : HProp := fun h =>
  (v = .null ∧ h = PMem.empty) ∨ ∃ b sz, v = .ptr b 0 ∧ heapBlock b sz h

theorem ownedOrNull_null {h : PMem} (hh : ownedOrNull .null h) : h = PMem.empty := by
  rcases hh with ⟨_, rfl⟩ | ⟨_, _, hc, _⟩
  · rfl
  · cases hc

/-- The stream's deallocator is zlib's own `zcfree` (what `inflateInit` installs when the
application gives none). A stream with an application-supplied deallocator needs that
function's contract in the table; this file does not cover it. -/
abbrev FreeIs (vals : String → Option Val) : Prop :=
  ∀ s, vals "zfree" = some (.fnPtr s) → s = "zcfree"

/-- `inflateEnd(strm)`: owns the stream, its state and the window (if there is one). On
failure nothing has changed; on success the state and the window have been freed and
`strm->state` is null. -/
def inflateEndSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧ FreeIs g.vals ∧
    (∃ op, g.vals "opaque" = some op) ∧
    ∃ wv, g.svals "window" = some wv ∧
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals,
        ownedOrNull wv] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ((∃ wv, g.svals "window" = some wv ∧
        sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals,
          ownedOrNull wv] h) ∨
      ∃ vals', sepList [sobj tags g.kd g.b zstreamL vals'] h ∧ vals' "state" = some .null)

/-- `inflateReset(strm)`: owns the stream, its state and the window. All three come back;
the window may have been freed (its pointer is then null). -/
def inflateResetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧ FreeIs g.vals ∧
    (∃ op, g.vals "opaque" = some op) ∧
    (∃ w : BitVec 32, g.svals "wbits" = some (.int .u32 w)) ∧
    (∃ r : BitVec 32, g.svals "reqbits" = some (.int .u32 r)) ∧
    (∃ rw : BitVec 32, g.svals "reqwrap" = some (.int .i32 rw)) ∧
    ∃ wv, g.svals "window" = some wv ∧
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals,
        ownedOrNull wv] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ vals' svals' wv',
      sepList [sobj tags g.kd g.b zstreamL vals', sobj tags .heap g.sb inflateStateL svals',
        ownedOrNull wv'] h ∧
      Checkable g.sb vals' svals' ∧ svals' "window" = some wv' ∧
      vals' "zfree" = g.vals "zfree" ∧ vals' "opaque" = g.vals "opaque" ∧
      StaysInit g.vals vals' ∧ StaysInit g.svals svals' ∧
      (StateInv g.sb g.svals → StateInv g.sb svals') ∧ (rv = .int .i32 0 → StateInv g.sb svals') ∧
      vals' "zalloc" = g.vals "zalloc" ∧ (wv' = .null ∨ g.svals "window" = some wv')

/-- `inflateReset2(strm, windowBits)`: as `inflateReset`, for any `windowBits`. It reads
`state->wbits` only when there is a window, and assigns `wrap`, `reqwrap`, `wbits` and
`reqbits` before it resets: `wbits` has to be initialised only if `window` is not null
(a state fresh from `inflateInit2_` has no window and nothing else initialised). The
window is the one it was given, or it has been freed. -/
def inflateReset2Spec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .int .i32]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => (∃ wb : BitVec 32, args = [.ptr g.b 0, .int .i32 wb]) ∧
    Checkable g.sb g.vals g.svals ∧ FreeIs g.vals ∧
    (∃ op, g.vals "opaque" = some op) ∧
    ∃ wv, g.svals "window" = some wv ∧
      (wv ≠ .null → ∃ w : BitVec 32, g.svals "wbits" = some (.int .u32 w)) ∧
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals,
        ownedOrNull wv] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ vals' svals' wv',
      sepList [sobj tags g.kd g.b zstreamL vals', sobj tags .heap g.sb inflateStateL svals',
        ownedOrNull wv'] h ∧
      Checkable g.sb vals' svals' ∧ svals' "window" = some wv' ∧
      vals' "zfree" = g.vals "zfree" ∧ vals' "opaque" = g.vals "opaque" ∧
      StaysInit g.vals vals' ∧ StaysInit g.svals svals' ∧
      (StateInv g.sb g.svals → StateInv g.sb svals') ∧ (rv = .int .i32 0 → StateInv g.sb svals') ∧
      vals' "zalloc" = g.vals "zalloc" ∧ (wv' = .null ∨ g.svals "window" = some wv')

/-- `inflatePrime(strm, bits, value)`: owns the stream and its state; `state->hold` is
initialised and the state satisfies `StateInv` (`bits ≤ 32`), which is what makes the
shift `(unsigned long)value << state->bits` defined: the guard
`state->bits + (uInt)bits > 32` is computed in `unsigned`, so for `state->bits` within 16
of `UINT_MAX` it wraps and lets a shift count of 64 or more through. Only `hold` and
`bits` change, and `bits` is still at most 32. -/
def inflatePrimeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .int .i32, .int .i32]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h =>
    (∃ bits value : BitVec 32, args = [.ptr g.b 0, .int .i32 bits, .int .i32 value]) ∧
    Checkable g.sb g.vals g.svals ∧ StateInv g.sb g.svals ∧
    (∃ hv : BitVec 64, g.svals "hold" = some (.int .u64 hv)) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ svals',
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL svals'] h ∧
      StateInv g.sb svals' ∧ StaysInit g.svals svals' ∧
      ∀ f, f ≠ "hold" → f ≠ "bits" → svals' f = g.svals f

/-- `inflateSyncPoint(strm)`: owns the stream and its state, reads `mode` and `bits`, and
changes nothing. -/
def inflateSyncPointSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧
    (∃ bv : BitVec 32, g.svals "bits" = some (.int .u32 bv)) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h

/-- `inflateUndermine(strm, subvert)`: owns the stream and its state; only `sane` changes. -/
def inflateUndermineSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .int .i32]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => (∃ sv : BitVec 32, args = [.ptr g.b 0, .int .i32 sv]) ∧
    Checkable g.sb g.vals g.svals ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ svals',
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL svals'] h ∧
      StaysInit g.svals svals' ∧ ∀ f, f ≠ "sane" → svals' f = g.svals f

/-- `inflateValidate(strm, check)`: owns the stream and its state, whose `wrap` and
`reqwrap` are initialised; only those two change. -/
def inflateValidateSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .int .i32]
  retTy := .int .i32
  ghost := OwnG
  pre := fun g args h => (∃ c : BitVec 32, args = [.ptr g.b 0, .int .i32 c]) ∧
    Checkable g.sb g.vals g.svals ∧
    (∃ w : BitVec 32, g.svals "wrap" = some (.int .i32 w)) ∧
    (∃ w : BitVec 32, g.svals "reqwrap" = some (.int .i32 w)) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ svals',
      sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL svals'] h ∧
      StaysInit g.svals svals' ∧ ∀ f, f ≠ "wrap" → f ≠ "reqwrap" → svals' f = g.svals f

/-- `inflateMark(strm)`: owns the stream and its state, whose `back`, `length` and `was`
are initialised; changes nothing. The sum it returns cannot overflow: `back` is an `int`,
so `back << 16` has at most 48 significant bits, and the other operand is an `unsigned`. -/
def inflateMarkSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .i64
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧
    (∃ x : BitVec 32, g.svals "back" = some (.int .i32 x)) ∧
    (∃ x : BitVec 32, g.svals "length" = some (.int .u32 x)) ∧
    (∃ x : BitVec 32, g.svals "was" = some (.int .u32 x)) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 64, rv = .int .i64 r) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h

/-- `inflateCodesUsed(strm)`: owns the stream and its state, which satisfies `StateInv`:
`state->next` points into `state->codes`, so that the pointer difference
`state->next - state->codes` is defined. Changes nothing. -/
def inflateCodesUsedSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp]
  retTy := .int .u64
  ghost := OwnG
  pre := fun g args h => args = [.ptr g.b 0] ∧ Checkable g.sb g.vals g.svals ∧
    StateInv g.sb g.svals ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h
  post := fun g _ rv h => (∃ r : BitVec 64, rv = .int .u64 r) ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals, sobj tags .heap g.sb inflateStateL g.svals] h

/-- The logical variables of `inflateGetHeader`: the stream, and the header object. -/
structure HeadG where
  o : OwnG
  /-- the block of `*head` -/
  hb : BlockId
  hkd : AllocKind
  hvals : String → Option Val

/-- `inflateGetHeader(strm, head)`: owns the stream, its state (with `wrap` initialised)
and the `gz_header` object `head` points to, which must be there: the function writes
`head->done` whenever the stream is a gzip stream. Only `state->head` and `head->done`
change; on success `state->head` points to the header. The header object goes back to the
caller: that `inflate` may later write to it through `state->head` is for the spec of
`inflate` to say. -/
def inflateGetHeaderSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, gz_headerp]
  retTy := .int .i32
  ghost := HeadG
  pre := fun g args h => args = [.ptr g.o.b 0, .ptr g.hb 0] ∧
    Checkable g.o.sb g.o.vals g.o.svals ∧
    (∃ w : BitVec 32, g.o.svals "wrap" = some (.int .i32 w)) ∧
    sepList [sobj tags g.o.kd g.o.b zstreamL g.o.vals, sobj tags .heap g.o.sb inflateStateL g.o.svals,
      sobj tags g.hkd g.hb gzHeaderL g.hvals] h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ svals' hvals',
      sepList [sobj tags g.o.kd g.o.b zstreamL g.o.vals, sobj tags .heap g.o.sb inflateStateL svals',
        sobj tags g.hkd g.hb gzHeaderL hvals'] h ∧
      StaysInit g.o.svals svals' ∧ StaysInit g.hvals hvals' ∧
      (∀ f, f ≠ "head" → svals' f = g.o.svals f) ∧ (∀ f, f ≠ "done" → hvals' f = g.hvals f) ∧
      (rv = .int .i32 0 → svals' "head" = some (.ptr g.hb 0) ∧ hvals' "done" = some (.int .i32 0))

/-- The parameter types of `memcpy` as `inflate.c` declares it. -/
abbrev size_t : CTy := .typedef "size_t" (.int .u64)

/-- The logical variables of `inflateGetDictionary`: the stream, the window, and the two
optional outputs. -/
structure DictG where
  o : OwnG
  /-- the window: its block and size -/
  wb : BlockId
  W : Nat
  /-- the caller's buffer for the dictionary -/
  db : BlockId
  dkd : AllocKind
  dsz : Nat
  /-- the caller's `uInt` for the length -/
  lb : BlockId
  lkd : AllocKind
  lv : Option Val

/-- The heap of `inflateGetDictionary`: the stream, its state, the window (if there is
one) and the two outputs (each may be null); `lv` is what the length cell holds. -/
def dictHeap (tags : TypeEnv) (g : DictG) (wv dv lpv : Val) (lv : Option Val) : List HProp :=
  [sobj tags g.o.kd g.o.b zstreamL g.o.vals, sobj tags .heap g.o.sb inflateStateL g.o.svals,
    orNull wv (.ptr g.wb 0) (buf .heap g.wb g.W),
    orNull dv (.ptr g.db 0) (buf g.dkd g.db g.dsz),
    orNull lpv (.ptr g.lb 0) (slot tags g.lkd g.lb uInt lv)]

/-- `inflateGetDictionary(strm, dictionary, dictLength)`: copies the `whave` bytes of the
sliding window to `dictionary` (if it is not null) and stores `whave` in `*dictLength`
(if it is not null). It relies on the invariant of the window: when `whave` is not zero
there is a window, of at least `whave` bytes, and `wnext ≤ whave`; and the caller's
buffer must have room for `whave` bytes (the API documents 32768). Nothing of the stream
changes. -/
def inflateGetDictionarySpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .ptr Bytef, .ptr uInt]
  retTy := .int .i32
  ghost := DictG
  pre := fun g args h => ∃ (dv lpv wv : Val) (wh wn : BitVec 32),
    args = [.ptr g.o.b 0, dv, lpv] ∧ Checkable g.o.sb g.o.vals g.o.svals ∧
    g.o.svals "window" = some wv ∧ g.o.svals "whave" = some (.int .u32 wh) ∧
    g.o.svals "wnext" = some (.int .u32 wn) ∧
    (wh.toNat ≠ 0 → wv ≠ .null ∧ wn.toNat ≤ wh.toNat ∧ wh.toNat ≤ g.W) ∧
    (dv ≠ .null → wh.toNat ≤ g.dsz) ∧
    sepList (dictHeap tags g wv dv lpv g.lv) h
  post := fun g args rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ (dv lpv wv : Val) (lv' : Option Val), args = [.ptr g.o.b 0, dv, lpv] ∧
      g.o.svals "window" = some wv ∧ sepList (dictHeap tags g wv dv lpv lv') h

/-- The stream's allocator is zlib's own `zcalloc` (what `inflateInit` installs when the
application gives none), as `FreeIs` says of the deallocator. -/
abbrev AllocIs (vals : String → Option Val) : Prop :=
  ∀ s, vals "zalloc" = some (.fnPtr s) → s = "zcalloc"

theorem FreeIs.of_eq {vals : String → Option Val} (h : vals "zfree" = some (.fnPtr "zcfree")) :
    FreeIs vals := by
  intro s hs
  rw [h] at hs
  cases hs
  rfl

/-- `zcalloc` as it is called through `strm->zalloc`, whose type `alloc_func` spells the
two counts `uInt`: the spec of `Zlib.ZutilSafety` with those parameter types. (A call does
not depend on how the parameter types are spelled; the lemma that transports validity of
a function between two such specs is not written yet, so this is the form assumed.) -/
def zcallocSpecU : FnSpec := { ZutilSafety.zcallocSpec with paramTys := [voidpf, uInt, uInt] }

/-- The logical variables of `inflateInit2_`: the stream, and the version string. -/
structure InitG where
  b : BlockId
  kd : AllocKind
  vals : String → Option Val
  /-- the block of the version string, the offset of `version` in it, its length -/
  vb : BlockId
  vo : Int
  vsn : Nat

/-- What `inflateInit2_` and `inflateInit_` establish. On failure the stream is back with
no state. On success (`Z_OK`) the caller also owns a fresh state object, checkable, with
no window, satisfying `StateInv`, and the stream's functions are zlib's own. -/
abbrev initPost (tags : TypeEnv) (g : InitG) (rv : Val) : HProp := fun h =>
  (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ((rv ≠ .int .i32 0 ∧ ∃ vals', sepList [sobj tags g.kd g.b zstreamL vals'] h ∧
        StaysInit g.vals vals') ∨
      (rv = .int .i32 0 ∧ ∃ sb vals' svals' wv',
        sepList [sobj tags g.kd g.b zstreamL vals', sobj tags .heap sb inflateStateL svals',
          ownedOrNull wv'] h ∧
        Checkable sb vals' svals' ∧ svals' "window" = some wv' ∧
        vals' "zalloc" = some (.fnPtr "zcalloc") ∧ vals' "zfree" = some (.fnPtr "zcfree") ∧
        StateInv sb svals' ∧ StaysInit g.vals vals'))

/-- `inflateInit2_(strm, windowBits, version, stream_size)`: owns the stream object, whose
`zalloc`, `zfree` and `opaque` are initialised (the API requires it) and are null or
zlib's own functions; `version` is null or a string the caller can read. On failure the
stream is back with no state. On success (`Z_OK`) the caller also owns a fresh state
object, checkable, with no window, satisfying `StateInv`, and the stream's functions are
zlib's own. The members of the state that the reset chain does not assign are not known
to be initialised: `memset` is given a spec that does not track what it writes. -/
def inflateInit2Spec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .int .i32, .ptr (.const_ (.int .i8)), .int .i32]
  retTy := .int .i32
  ghost := InitG
  pre := fun g args h => ∃ (wb ss : BitVec 32) (vv : Val),
    args = [.ptr g.b 0, .int .i32 wb, vv, .int .i32 ss] ∧
    (vv = .null ∨ vv = .ptr g.vb (Int64.ofInt g.vo)) ∧
    (∃ za, g.vals "zalloc" = some za) ∧ (∃ zf, g.vals "zfree" = some zf) ∧
    (∃ op, g.vals "opaque" = some op) ∧ AllocIs g.vals ∧ FreeIs g.vals ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals] h
  ro := fun g args F => ∀ a b c, args = [a, b, .ptr g.vb (Int64.ofInt g.vo), c] →
    CStr tags F g.vb (.int .i8) g.vo g.vsn
  post := fun g _ rv h => initPost tags g rv h

/-- `inflateInit_(strm, version, stream_size)`: `inflateInit2_` with the default window
size; the same contract. -/
def inflateInitSpec (tags : TypeEnv) : FnSpec where
  paramTys := [z_streamp, .ptr (.const_ (.int .i8)), .int .i32]
  retTy := .int .i32
  ghost := InitG
  pre := fun g args h => ∃ (ss : BitVec 32) (vv : Val),
    args = [.ptr g.b 0, vv, .int .i32 ss] ∧
    (vv = .null ∨ vv = .ptr g.vb (Int64.ofInt g.vo)) ∧
    (∃ za, g.vals "zalloc" = some za) ∧ (∃ zf, g.vals "zfree" = some zf) ∧
    (∃ op, g.vals "opaque" = some op) ∧ AllocIs g.vals ∧ FreeIs g.vals ∧
    sepList [sobj tags g.kd g.b zstreamL g.vals] h
  ro := fun g args F => ∀ a c, args = [a, .ptr g.vb (Int64.ofInt g.vo), c] →
    CStr tags F g.vb (.int .i8) g.vo g.vsn
  post := fun g _ rv h => initPost tags g rv h

/-- The logical variables of `syncsearch`: the state object, and the bytes to search. -/
structure SyncG where
  sb : BlockId
  svals : String → Option Val
  /-- the buffer: its block, the offset of `buf` in it, its length -/
  bb : BlockId
  bo : Int
  blen : Nat

/-- What changes while `syncsearch` loops: `next`, which stays at most `len`, and `got`. -/
structure SyncV (len : BitVec 32) where
  nx : BitVec 32
  g : BitVec 32
  h : nx.toNat ≤ len.toNat

/-- `syncsearch(have, buf, len)`: `have` is the address of the member `have` of an owned
state object (the only way the file calls it), and that member is initialised; `buf`
points to `len` readable bytes of the caller's frame, and may be anything when `len` is
zero. Only `state->have` changes, and the result is at most `len`. -/
def syncsearchSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .u32), .ptr (.const_ (.int .u8)), .int .u32]
  retTy := .int .u32
  ghost := SyncG
  pre := fun g args h => ∃ (bufv : Val) (len hv : BitVec 32),
    args = [.ptr g.sb (Int64.ofInt ((156 : Nat) : Int)), bufv, .int .u32 len] ∧
    (len.toNat ≠ 0 → bufv = .ptr g.bb (Int64.ofInt g.bo) ∧ 0 ≤ g.bo ∧ g.bo + len.toNat ≤ g.blen) ∧
    g.svals "have" = some (.int .u32 hv) ∧
    sepList [sobj tags .heap g.sb inflateStateL g.svals] h
  ro := fun g args F => ∀ a c, args = [a, .ptr g.bb (Int64.ofInt g.bo), c] →
    FArr tags F g.bb (.int .u8) g.blen
  post := fun g args rv h =>
    (∃ r : BitVec 32, rv = .int .u32 r ∧
      ∀ a b (len : BitVec 32), args = [a, b, .int .u32 len] → r.toNat ≤ len.toNat) ∧
    ∃ svals', sepList [sobj tags .heap g.sb inflateStateL svals'] h ∧ StaysInit g.svals svals' ∧
      (∃ x : BitVec 32, svals' "have" = some (.int .u32 x)) ∧ ∀ f, f ≠ "have" → svals' f = g.svals f

end Zlib.InflateSafety

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zlib.Code.Inflate

open C99 C99.Sem Zlib.InflateSafety

c_link_alias C2L_HIDDEN := hidden

c_tu_begin inflateTU "inflate.c"


c_typedef unsigned long size_t;

c_typedef unsigned char Byte;

c_typedef unsigned int uInt;

c_typedef unsigned long uLong;

c_typedef Byte Bytef;

c_typedef void * voidpf;

c_typedef voidpf (*alloc_func)(voidpf, uInt, uInt);

c_typedef void (*free_func)(voidpf, voidpf);

c_fwd struct internal_state;

c_struct z_stream_s {
  Bytef * next_in;
  uInt avail_in;
  uLong total_in;
  Bytef * next_out;
  uInt avail_out;
  uLong total_out;
  char * msg;
  struct internal_state * state;
  alloc_func zalloc;
  free_func zfree;
  voidpf opaque;
  int data_type;
  uLong adler;
  uLong reserved;
};

c_typedef struct z_stream_s z_stream;

c_typedef z_stream * z_streamp;

c_struct gz_header_s {
  int text;
  uLong time;
  int xflags;
  int os;
  Bytef * extra;
  uInt extra_len;
  uInt extra_max;
  Bytef * name;
  uInt name_max;
  Bytef * comment;
  uInt comm_max;
  int hcrc;
  int done;
};

c_typedef struct gz_header_s gz_header;

c_typedef gz_header * gz_headerp;

c_proto extern int inflateReset(z_streamp strm);

c_proto extern int inflateReset2(z_streamp strm, int windowBits);

c_proto extern uLong adler32(uLong adler, const Bytef * buf, uInt len);

c_proto extern uLong crc32(uLong crc, const Bytef * buf, uInt len);

c_proto extern int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size);

c_proto extern int inflateResetKeep(z_streamp arg0);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto voidpf C2L_HIDDEN zcalloc(voidpf opaque, unsigned int items, unsigned int size);

c_proto void C2L_HIDDEN zcfree(voidpf opaque, voidpf ptr);

c_typedef struct {
  unsigned char op;
  unsigned char bits;
  unsigned short val;
} code;

c_typedef enum { CODES, LENS, DISTS } codetype;

c_proto int C2L_HIDDEN inflate_table(codetype type, unsigned short * lens, unsigned int codes, code * * table, unsigned int * bits, unsigned short * work);

c_fwd struct inflate_state;

c_proto void C2L_HIDDEN inflate_fixed(struct inflate_state * state);

c_typedef enum { HEAD = 16180, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC } inflate_mode;

c_struct inflate_state {
  z_streamp strm;
  inflate_mode mode;
  int last;
  int wrap;
  int reqwrap;
  int havedict;
  int flags;
  unsigned int dmax;
  unsigned long check;
  unsigned long total;
  gz_headerp head;
  unsigned int reqbits;
  unsigned int wbits;
  unsigned int wsize;
  unsigned int whave;
  unsigned int wnext;
  unsigned char * window;
  unsigned long hold;
  unsigned int bits;
  unsigned int length;
  unsigned int offset;
  unsigned int extra;
  const code * lencode;
  const code * distcode;
  unsigned int lenbits;
  unsigned int distbits;
  unsigned int ncode;
  unsigned int nlen;
  unsigned int ndist;
  unsigned int have;
  code * next;
  unsigned short lens[320];
  unsigned short work[288];
  code codes[1732];
  int sane;
  int back;
  unsigned int was;
};

c_proto void C2L_HIDDEN inflate_fast(z_streamp strm, unsigned int start);

#[unproved]
c_fn static int inflateStateCheck(z_streamp strm) {
  struct inflate_state * state;
  if (strm == 0 || strm->zalloc == (alloc_func)0 || strm->zfree == (free_func)0)
    return 1;
  state = (struct inflate_state *)strm->state;
  if (state == 0 || state->strm != strm || state->mode < HEAD || state->mode > SYNC)
    return 1;
  return 0;
}

def «inflateStateCheck» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateStateCheck where
  contract := inflateStateCheckSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateStateCheck => «inflateStateCheck»

#[unproved]
c_fn int inflateResetKeep(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  strm->total_in = strm->total_out = state->total = 0;
  strm->msg = 0;
  strm->data_type = 0;
  if (state->wrap)
    strm->adler = state->wrap & 1;
  state->mode = HEAD;
  state->last = 0;
  state->havedict = 0;
  state->flags = -1;
  state->dmax = 32768U;
  state->head = 0;
  state->hold = 0;
  state->bits = 0;
  state->lencode = state->distcode = state->next = state->codes;
  state->sane = 1;
  state->back = -1;
  ;
  return 0;
}

def «inflateResetKeep» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateResetKeep where
  contract := inflateResetKeepSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateResetKeep => «inflateResetKeep»

#[unproved]
c_fn int inflateReset(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (state->wbits != state->reqbits) {
    if (state->window != 0) {
      (*((strm)->zfree))((strm)->opaque, (voidpf)(state->window));
      state->window = 0;
    }
    state->wbits = state->reqbits;
  }
  state->wrap = state->reqwrap;
  state->wsize = 0;
  state->whave = 0;
  state->wnext = 0;
  return inflateResetKeep(strm);
}

def «inflateReset» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateReset where
  contract := inflateResetSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateReset => «inflateReset»

#[unproved]
c_fn int inflateReset2(z_streamp strm, int windowBits) {
  int wrap;
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (windowBits < 0) {
    if (windowBits < -15)
      return (-2);
    wrap = 0;
    windowBits = -windowBits;
  } else {
    wrap = (windowBits >> 4) + 5;
    if (windowBits < 48)
      windowBits &= 15;
  }
  if (windowBits && (windowBits < 8 || windowBits > 15))
    return (-2);
  if (state->window != 0 && state->wbits != (unsigned int)windowBits) {
    (*((strm)->zfree))((strm)->opaque, (voidpf)(state->window));
    state->window = 0;
  }
  state->reqwrap = state->wrap = wrap;
  state->reqbits = state->wbits = (unsigned int)windowBits;
  return inflateReset(strm);
}

def «inflateReset2» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateReset2 where
  contract := inflateReset2Spec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateReset2 => «inflateReset2»

#[unproved]
c_fn int inflateInit2_(z_streamp strm, int windowBits, const char * version, int stream_size) {
  int ret;
  struct inflate_state * state;
  if (version == 0 || version[0] != "1.4.0.1-motley"[0] || stream_size != (int)((sizeof(z_stream))))
    return (-6);
  if (strm == 0)
    return (-2);
  strm->msg = 0;
  if (strm->zalloc == (alloc_func)0) {
    strm->zalloc = zcalloc;
    strm->opaque = (voidpf)0;
  }
  if (strm->zfree == (free_func)0)
    strm->zfree = zcfree;
  state = (struct inflate_state *)(*((strm)->zalloc))((strm)->opaque, (1), ((sizeof(struct inflate_state))));
  if (state == 0)
    return (-4);
  memset(state, 0, (sizeof(struct inflate_state)));
  ;
  strm->state = (struct internal_state *)state;
  state->strm = strm;
  state->window = 0;
  state->mode = HEAD;
  ret = inflateReset2(strm, windowBits);
  if (ret != 0) {
    (*((strm)->zfree))((strm)->opaque, (voidpf)(state));
    strm->state = 0;
  }
  return ret;
}

def «inflateInit2_» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateInit2_ where
  contract := inflateInit2Spec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateInit2_ => «inflateInit2_»

#[unproved]
c_fn int inflateInit_(z_streamp strm, const char * version, int stream_size) {
  return inflateInit2_(strm, 15, version, stream_size);
}

def «inflateInit_» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateInit_ where
  contract := inflateInitSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateInit_ => «inflateInit_»

#[unproved]
c_fn int inflatePrime(z_streamp strm, int bits, int value) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  if (bits == 0)
    return 0;
  state = (struct inflate_state *)strm->state;
  if (bits < 0) {
    state->hold = 0;
    state->bits = 0;
    return 0;
  }
  if (bits > 16 || state->bits + (uInt)bits > 32)
    return (-2);
  value &= (1L << bits) - 1;
  state->hold += (unsigned long)value << state->bits;
  state->bits += (uInt)bits;
  return 0;
}

def «inflatePrime» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflatePrime where
  contract := inflatePrimeSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflatePrime => «inflatePrime»

#[unproved]
c_fn static int updatewindow(z_streamp strm, const Bytef * end, unsigned int copy) {
  struct inflate_state * state;
  unsigned int dist;
  state = (struct inflate_state *)strm->state;
  if (state->window == 0) {
    state->window = (unsigned char *)(*((strm)->zalloc))((strm)->opaque, (1U << state->wbits), ((sizeof(unsigned char))));
    if (state->window == 0)
      return 1;
  }
  if (state->wsize == 0) {
    state->wsize = 1U << state->wbits;
    state->wnext = 0;
    state->whave = 0;
  }
  if (copy >= state->wsize) {
    memcpy(state->window, end - state->wsize, state->wsize);
    state->wnext = 0;
    state->whave = state->wsize;
  } else {
    dist = state->wsize - state->wnext;
    if (dist > copy)
      dist = copy;
    memcpy(state->window + state->wnext, end - copy, dist);
    copy -= dist;
    if (copy) {
      memcpy(state->window, end - copy, copy);
      state->wnext = copy;
      state->whave = state->wsize;
    } else {
      state->wnext += dist;
      if (state->wnext == state->wsize)
        state->wnext = 0;
      if (state->whave < state->wsize)
        state->whave += dist;
    }
  }
  return 0;
}

abbrev «updatewindow» := inflateTU_fn_updatewindow

#[unproved]
c_fn int inflate(z_streamp strm, int flush) {
  struct inflate_state * state;
  unsigned char * next;
  unsigned char * put;
  unsigned int have;
  unsigned int left;
  unsigned long hold;
  unsigned int bits;
  unsigned int in;
  unsigned int out;
  unsigned int copy;
  unsigned char * from;
  code here;
  code last;
  unsigned int len;
  int ret;
  unsigned char hbuf[4];
  static const unsigned short order[19] = {
    16, 17, 18, 0, 8, 7, 9, 6,
    10, 5, 11, 4, 12, 3, 13, 2,
    14, 1, 15
  };
  if (inflateStateCheck(strm) || strm->next_out == 0 || (strm->next_in == 0 && strm->avail_in != 0))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (state->mode == TYPE)
    state->mode = TYPEDO;
  do {
    put = strm->next_out;
    left = strm->avail_out;
    next = strm->next_in;
    have = strm->avail_in;
    hold = state->hold;
    bits = state->bits;
  } while (0);
  in = have;
  out = left;
  ret = 0;
  for (; ; )
    switch (state->mode) {
    case HEAD:
      if (state->wrap == 0) {
        state->mode = TYPEDO;
        break;
      }
    do {
      while (bits < (unsigned int)(16))
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
    } while (0);
    if ((state->wrap & 2) && hold == 35615) {
      if (state->wbits == 0)
        state->wbits = 15;
      state->check = crc32(0L, 0, 0);
      do {
        hbuf[0] = (unsigned char)(hold);
        hbuf[1] = (unsigned char)((hold) >> 8);
        state->check = crc32(state->check, hbuf, 2);
      } while (0);
      do {
        hold = 0;
        bits = 0;
      } while (0);
      state->mode = FLAGS;
      break;
    }
    if (state->head != 0)
      state->head->done = -1;
    if (!(state->wrap & 1) || ((((unsigned int)hold & ((1U << (8)) - 1)) << 8) + (hold >> 8)) % 31) {
      strm->msg = (char *)"incorrect header check";
      state->mode = BAD;
      break;
    }
    if (((unsigned int)hold & ((1U << (4)) - 1)) != 8) {
      strm->msg = (char *)"unknown compression method";
      state->mode = BAD;
      break;
    }
    do {
      hold >>= (4);
      bits -= (unsigned int)(4);
    } while (0);
    len = ((unsigned int)hold & ((1U << (4)) - 1)) + 8;
    if (len > 15 || (state->wbits != 0 && len > state->wbits)) {
      strm->msg = (char *)"invalid window size";
      state->mode = BAD;
      break;
    }
    if (state->wbits == 0)
      state->wbits = len;
    state->dmax = 1U << len;
    state->flags = 0;
    ;
    strm->adler = state->check = adler32(0L, 0, 0);
    state->mode = hold & 512 ? DICTID : TYPE;
    do {
      hold = 0;
      bits = 0;
    } while (0);
    break;
    case FLAGS:
      do {
        while (bits < (unsigned int)(16))
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    state->flags = (int)(hold);
    if ((state->flags & 255) != 8) {
      strm->msg = (char *)"unknown compression method";
      state->mode = BAD;
      break;
    }
    if (state->flags & 57344) {
      strm->msg = (char *)"unknown header flags set";
      state->mode = BAD;
      break;
    }
    if (state->head != 0)
      state->head->text = (int)((hold >> 8) & 1);
    if ((state->flags & 512) && (state->wrap & 4))
      do {
        hbuf[0] = (unsigned char)(hold);
        hbuf[1] = (unsigned char)((hold) >> 8);
        state->check = crc32(state->check, hbuf, 2);
      } while (0);
    do {
      hold = 0;
      bits = 0;
    } while (0);
    state->mode = TIME;
    case TIME:
      do {
        while (bits < (unsigned int)(32))
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    if (state->head != 0)
      state->head->time = hold;
    if ((state->flags & 512) && (state->wrap & 4))
      do {
        hbuf[0] = (unsigned char)(hold);
        hbuf[1] = (unsigned char)((hold) >> 8);
        hbuf[2] = (unsigned char)((hold) >> 16);
        hbuf[3] = (unsigned char)((hold) >> 24);
        state->check = crc32(state->check, hbuf, 4);
      } while (0);
    do {
      hold = 0;
      bits = 0;
    } while (0);
    state->mode = OS;
    case OS:
      do {
        while (bits < (unsigned int)(16))
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    if (state->head != 0) {
      state->head->xflags = (int)(hold & 255);
      state->head->os = (int)(hold >> 8);
    }
    if ((state->flags & 512) && (state->wrap & 4))
      do {
        hbuf[0] = (unsigned char)(hold);
        hbuf[1] = (unsigned char)((hold) >> 8);
        state->check = crc32(state->check, hbuf, 2);
      } while (0);
    do {
      hold = 0;
      bits = 0;
    } while (0);
    state->mode = EXLEN;
    case EXLEN:
      if (state->flags & 1024) {
        do {
          while (bits < (unsigned int)(16))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        state->length = (unsigned int)(hold);
        if (state->head != 0)
          state->head->extra_len = (unsigned int)hold;
        if ((state->flags & 512) && (state->wrap & 4))
          do {
            hbuf[0] = (unsigned char)(hold);
            hbuf[1] = (unsigned char)((hold) >> 8);
            state->check = crc32(state->check, hbuf, 2);
          } while (0);
        do {
          hold = 0;
          bits = 0;
        } while (0);
      } else
        if (state->head != 0)
          state->head->extra = 0;
    state->mode = EXTRA;
    case EXTRA:
      if (state->flags & 1024) {
        copy = state->length;
        if (copy > have)
          copy = have;
        if (copy) {
          if (state->head != 0 && state->head->extra != 0 && (len = state->head->extra_len - state->length) < state->head->extra_max) {
            memcpy(state->head->extra + len, next, len + copy > state->head->extra_max ? state->head->extra_max - len : copy);
          }
          if ((state->flags & 512) && (state->wrap & 4))
            state->check = crc32(state->check, next, copy);
          have -= copy;
          next += copy;
          state->length -= copy;
        }
        if (state->length)
          goto inf_leave;
      }
    state->length = 0;
    state->mode = NAME;
    case NAME:
      if (state->flags & 2048) {
        if (have == 0)
          goto inf_leave;
        copy = 0;
        do {
          len = (unsigned int)(next[copy++]);
          if (state->head != 0 && state->head->name != 0 && state->length < state->head->name_max)
            state->head->name[state->length++] = (Bytef)len;
        } while (len && copy < have);
        if ((state->flags & 512) && (state->wrap & 4))
          state->check = crc32(state->check, next, copy);
        have -= copy;
        next += copy;
        if (len)
          goto inf_leave;
      } else
        if (state->head != 0)
          state->head->name = 0;
    state->length = 0;
    state->mode = COMMENT;
    case COMMENT:
      if (state->flags & 4096) {
        if (have == 0)
          goto inf_leave;
        copy = 0;
        do {
          len = (unsigned int)(next[copy++]);
          if (state->head != 0 && state->head->comment != 0 && state->length < state->head->comm_max)
            state->head->comment[state->length++] = (Bytef)len;
        } while (len && copy < have);
        if ((state->flags & 512) && (state->wrap & 4))
          state->check = crc32(state->check, next, copy);
        have -= copy;
        next += copy;
        if (len)
          goto inf_leave;
      } else
        if (state->head != 0)
          state->head->comment = 0;
    state->mode = HCRC;
    case HCRC:
      if (state->flags & 512) {
        do {
          while (bits < (unsigned int)(16))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        if ((state->wrap & 4) && hold != (state->check & 65535)) {
          strm->msg = (char *)"header crc mismatch";
          state->mode = BAD;
          break;
        }
        do {
          hold = 0;
          bits = 0;
        } while (0);
      }
    if (state->head != 0) {
      state->head->hcrc = (int)((state->flags >> 9) & 1);
      state->head->done = 1;
    }
    strm->adler = state->check = crc32(0L, 0, 0);
    state->mode = TYPE;
    break;
    case DICTID:
      do {
        while (bits < (unsigned int)(32))
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    strm->adler = state->check = ((((hold) >> 24) & 255) + (((hold) >> 8) & 65280) + (((hold) & 65280) << 8) + (((hold) & 255) << 24));
    do {
      hold = 0;
      bits = 0;
    } while (0);
    state->mode = DICT;
    case DICT:
      if (state->havedict == 0) {
        do {
          strm->next_out = put;
          strm->avail_out = left;
          strm->next_in = next;
          strm->avail_in = have;
          state->hold = hold;
          state->bits = bits;
        } while (0);
        strm->total_in += in - strm->avail_in;
        return 2;
      }
    strm->adler = state->check = adler32(0L, 0, 0);
    state->mode = TYPE;
    case TYPE:
      if (flush == 5 || flush == 6)
        goto inf_leave;
    case TYPEDO:
      if (state->last) {
        do {
          hold >>= bits & 7;
          bits -= bits & 7;
        } while (0);
        state->mode = CHECK;
        break;
      }
    do {
      while (bits < (unsigned int)(3))
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
    } while (0);
    state->last = ((unsigned int)hold & ((1U << (1)) - 1));
    do {
      hold >>= (1);
      bits -= (unsigned int)(1);
    } while (0);
    switch (((unsigned int)hold & ((1U << (2)) - 1))) {
    case 0:
      ;
    state->mode = STORED;
    break;
    case 1:
      inflate_fixed(state);
    ;
    state->mode = LEN_;
    if (flush == 6) {
      do {
        hold >>= (2);
        bits -= (unsigned int)(2);
      } while (0);
      goto inf_leave;
    }
    break;
    case 2:
      ;
    state->mode = TABLE;
    break;
    default:
      strm->msg = (char *)"invalid block type";
    state->mode = BAD;
    }
    do {
      hold >>= (2);
      bits -= (unsigned int)(2);
    } while (0);
    break;
    case STORED:
      do {
        hold >>= bits & 7;
        bits -= bits & 7;
      } while (0);
    do {
      while (bits < (unsigned int)(32))
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
    } while (0);
    if ((hold & 65535) != ((hold >> 16) ^ 65535)) {
      strm->msg = (char *)"invalid stored block lengths";
      state->mode = BAD;
      break;
    }
    state->length = (unsigned int)hold & 65535;
    ;
    do {
      hold = 0;
      bits = 0;
    } while (0);
    state->mode = COPY_;
    if (flush == 6)
      goto inf_leave;
    case COPY_:
      state->mode = COPY;
    case COPY:
      copy = state->length;
    if (copy) {
      if (copy > have)
        copy = have;
      if (copy > left)
        copy = left;
      if (copy == 0)
        goto inf_leave;
      memcpy(put, next, copy);
      have -= copy;
      next += copy;
      left -= copy;
      put += copy;
      state->length -= copy;
      break;
    }
    ;
    state->mode = TYPE;
    break;
    case TABLE:
      do {
        while (bits < (unsigned int)(14))
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
      } while (0);
    state->nlen = ((unsigned int)hold & ((1U << (5)) - 1)) + 257;
    do {
      hold >>= (5);
      bits -= (unsigned int)(5);
    } while (0);
    state->ndist = ((unsigned int)hold & ((1U << (5)) - 1)) + 1;
    do {
      hold >>= (5);
      bits -= (unsigned int)(5);
    } while (0);
    state->ncode = ((unsigned int)hold & ((1U << (4)) - 1)) + 4;
    do {
      hold >>= (4);
      bits -= (unsigned int)(4);
    } while (0);
    if (state->nlen > 286 || state->ndist > 30) {
      strm->msg = (char *)"too many length or distance symbols";
      state->mode = BAD;
      break;
    }
    ;
    state->have = 0;
    state->mode = LENLENS;
    case LENLENS:
      while (state->have < state->ncode) {
        do {
          while (bits < (unsigned int)(3))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        state->lens[order[state->have++]] = (unsigned short)((unsigned int)hold & ((1U << (3)) - 1));
        do {
          hold >>= (3);
          bits -= (unsigned int)(3);
        } while (0);
      }
    while (state->have < 19)
      state->lens[order[state->have++]] = 0;
    state->next = state->codes;
    state->lencode = state->distcode = (const code *)(state->next);
    state->lenbits = 7;
    ret = inflate_table(CODES, state->lens, 19, &(state->next), &(state->lenbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid code lengths set";
      state->mode = BAD;
      break;
    }
    ;
    state->have = 0;
    state->mode = CODELENS;
    case CODELENS:
      while (state->have < state->nlen + state->ndist) {
        for (; ; ) {
          here = state->lencode[((unsigned int)hold & ((1U << (state->lenbits)) - 1))];
          if ((unsigned int)(here.bits) <= bits)
            break;
          do {
            if (have == 0)
              goto inf_leave;
            have.-;
            hold += (unsigned long)(*next++) << bits;
            bits += 8;
          } while (0);
        }
        if (here.val < 16) {
          do {
            hold >>= (here.bits);
            bits -= (unsigned int)(here.bits);
          } while (0);
          state->lens[state->have++] = here.val;
        } else {
          if (here.val == 16) {
            do {
              while (bits < (unsigned int)(here.bits + 2))
                do {
                  if (have == 0)
                    goto inf_leave;
                  have.-;
                  hold += (unsigned long)(*next++) << bits;
                  bits += 8;
                } while (0);
            } while (0);
            do {
              hold >>= (here.bits);
              bits -= (unsigned int)(here.bits);
            } while (0);
            if (state->have == 0) {
              strm->msg = (char *)"invalid bit length repeat";
              state->mode = BAD;
              break;
            }
            len = state->lens[state->have - 1];
            copy = 3 + ((unsigned int)hold & ((1U << (2)) - 1));
            do {
              hold >>= (2);
              bits -= (unsigned int)(2);
            } while (0);
          } else
            if (here.val == 17) {
              do {
                while (bits < (unsigned int)(here.bits + 3))
                  do {
                    if (have == 0)
                      goto inf_leave;
                    have.-;
                    hold += (unsigned long)(*next++) << bits;
                    bits += 8;
                  } while (0);
              } while (0);
              do {
                hold >>= (here.bits);
                bits -= (unsigned int)(here.bits);
              } while (0);
              len = 0;
              copy = 3 + ((unsigned int)hold & ((1U << (3)) - 1));
              do {
                hold >>= (3);
                bits -= (unsigned int)(3);
              } while (0);
            } else {
              do {
                while (bits < (unsigned int)(here.bits + 7))
                  do {
                    if (have == 0)
                      goto inf_leave;
                    have.-;
                    hold += (unsigned long)(*next++) << bits;
                    bits += 8;
                  } while (0);
              } while (0);
              do {
                hold >>= (here.bits);
                bits -= (unsigned int)(here.bits);
              } while (0);
              len = 0;
              copy = 11 + ((unsigned int)hold & ((1U << (7)) - 1));
              do {
                hold >>= (7);
                bits -= (unsigned int)(7);
              } while (0);
            }
          if (state->have + copy > state->nlen + state->ndist) {
            strm->msg = (char *)"invalid bit length repeat";
            state->mode = BAD;
            break;
          }
          while (copy.-)
            state->lens[state->have++] = (unsigned short)len;
        }
      }
    if (state->mode == BAD)
      break;
    if (state->lens[256] == 0) {
      strm->msg = (char *)"invalid code -- missing end-of-block";
      state->mode = BAD;
      break;
    }
    state->next = state->codes;
    state->lencode = (const code *)(state->next);
    state->lenbits = 10;
    ret = inflate_table(LENS, state->lens, state->nlen, &(state->next), &(state->lenbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid literal/lengths set";
      state->mode = BAD;
      break;
    }
    state->distcode = (const code *)(state->next);
    state->distbits = 8;
    ret = inflate_table(DISTS, state->lens + state->nlen, state->ndist, &(state->next), &(state->distbits), state->work);
    if (ret) {
      strm->msg = (char *)"invalid distances set";
      state->mode = BAD;
      break;
    }
    ;
    state->mode = LEN_;
    if (flush == 6)
      goto inf_leave;
    case LEN_:
      state->mode = LEN;
    case LEN:
      if (have >= 6 && left >= 258 && bits < 8) {
        do {
          strm->next_out = put;
          strm->avail_out = left;
          strm->next_in = next;
          strm->avail_in = have;
          state->hold = hold;
          state->bits = bits;
        } while (0);
        inflate_fast(strm, out);
        do {
          put = strm->next_out;
          left = strm->avail_out;
          next = strm->next_in;
          have = strm->avail_in;
          hold = state->hold;
          bits = state->bits;
        } while (0);
        if (state->mode == TYPE)
          state->back = -1;
        break;
      }
    state->back = 0;
    for (; ; ) {
      here = state->lencode[((unsigned int)hold & ((1U << (state->lenbits)) - 1))];
      if ((unsigned int)(here.bits) <= bits)
        break;
      do {
        if (have == 0)
          goto inf_leave;
        have.-;
        hold += (unsigned long)(*next++) << bits;
        bits += 8;
      } while (0);
    }
    if (here.op && (here.op & 240) == 0) {
      last = here;
      for (; ; ) {
        here = state->lencode[last.val + (((unsigned int)hold & ((1U << (last.bits + last.op)) - 1)) >> last.bits)];
        if ((unsigned int)(last.bits + here.bits) <= bits)
          break;
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
      do {
        hold >>= (last.bits);
        bits -= (unsigned int)(last.bits);
      } while (0);
      state->back += last.bits;
    }
    do {
      hold >>= (here.bits);
      bits -= (unsigned int)(here.bits);
    } while (0);
    state->back += here.bits;
    state->length = (unsigned int)here.val;
    if ((int)(here.op) == 0) {
      ;
      state->mode = LIT;
      break;
    }
    if (here.op & 32) {
      ;
      state->back = -1;
      state->mode = TYPE;
      break;
    }
    if (here.op & 64) {
      strm->msg = (char *)"invalid literal/length code";
      state->mode = BAD;
      break;
    }
    state->extra = (unsigned int)(here.op) & 15;
    state->mode = LENEXT;
    case LENEXT:
      if (state->extra) {
        do {
          while (bits < (unsigned int)(state->extra))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        state->length += ((unsigned int)hold & ((1U << (state->extra)) - 1));
        do {
          hold >>= (state->extra);
          bits -= (unsigned int)(state->extra);
        } while (0);
        state->back += state->extra;
      }
    ;
    state->was = state->length;
    state->mode = DIST;
    case DIST:
      for (; ; ) {
        here = state->distcode[((unsigned int)hold & ((1U << (state->distbits)) - 1))];
        if ((unsigned int)(here.bits) <= bits)
          break;
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
    if ((here.op & 240) == 0) {
      last = here;
      for (; ; ) {
        here = state->distcode[last.val + (((unsigned int)hold & ((1U << (last.bits + last.op)) - 1)) >> last.bits)];
        if ((unsigned int)(last.bits + here.bits) <= bits)
          break;
        do {
          if (have == 0)
            goto inf_leave;
          have.-;
          hold += (unsigned long)(*next++) << bits;
          bits += 8;
        } while (0);
      }
      do {
        hold >>= (last.bits);
        bits -= (unsigned int)(last.bits);
      } while (0);
      state->back += last.bits;
    }
    do {
      hold >>= (here.bits);
      bits -= (unsigned int)(here.bits);
    } while (0);
    state->back += here.bits;
    if (here.op & 64) {
      strm->msg = (char *)"invalid distance code";
      state->mode = BAD;
      break;
    }
    state->offset = (unsigned int)here.val;
    state->extra = (unsigned int)(here.op) & 15;
    state->mode = DISTEXT;
    case DISTEXT:
      if (state->extra) {
        do {
          while (bits < (unsigned int)(state->extra))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        state->offset += ((unsigned int)hold & ((1U << (state->extra)) - 1));
        do {
          hold >>= (state->extra);
          bits -= (unsigned int)(state->extra);
        } while (0);
        state->back += state->extra;
      }
    ;
    state->mode = MATCH;
    case MATCH:
      if (left == 0)
        goto inf_leave;
    copy = out - left;
    if (state->offset > copy) {
      copy = state->offset - copy;
      if (copy > state->whave) {
        if (state->sane) {
          strm->msg = (char *)"invalid distance too far back";
          state->mode = BAD;
          break;
        }
      }
      if (copy > state->wnext) {
        copy -= state->wnext;
        from = state->window + (state->wsize - copy);
      } else
        from = state->window + (state->wnext - copy);
      if (copy > state->length)
        copy = state->length;
    } else {
      from = put - state->offset;
      copy = state->length;
    }
    if (copy > left)
      copy = left;
    left -= copy;
    state->length -= copy;
    do {
      *put++ = *from++;
    } while (.-copy);
    if (state->length == 0)
      state->mode = LEN;
    break;
    case LIT:
      if (left == 0)
        goto inf_leave;
    *put++ = (unsigned char)(state->length);
    left.-;
    state->mode = LEN;
    break;
    case CHECK:
      if (state->wrap) {
        do {
          while (bits < (unsigned int)(32))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        out -= left;
        strm->total_out += out;
        state->total += out;
        if ((state->wrap & 4) && out)
          strm->adler = state->check = (state->flags ? crc32(state->check, put - out, out) : adler32(state->check, put - out, out));
        out = left;
        if ((state->wrap & 4) && (state->flags ? hold : ((((hold) >> 24) & 255) + (((hold) >> 8) & 65280) + (((hold) & 65280) << 8) + (((hold) & 255) << 24))) != state->check) {
          strm->msg = (char *)"incorrect data check";
          state->mode = BAD;
          break;
        }
        do {
          hold = 0;
          bits = 0;
        } while (0);
        ;
      }
    state->mode = LENGTH;
    case LENGTH:
      if (state->wrap && state->flags) {
        do {
          while (bits < (unsigned int)(32))
            do {
              if (have == 0)
                goto inf_leave;
              have.-;
              hold += (unsigned long)(*next++) << bits;
              bits += 8;
            } while (0);
        } while (0);
        if ((state->wrap & 4) && hold != (state->total & 4294967295U)) {
          strm->msg = (char *)"incorrect length check";
          state->mode = BAD;
          break;
        }
        do {
          hold = 0;
          bits = 0;
        } while (0);
        ;
      }
    state->mode = DONE;
    case DONE:
      ret = 1;
    goto inf_leave;
    case BAD:
      ret = (-3);
    goto inf_leave;
    case MEM:
      return (-4);
    case SYNC:
    default:
      return (-2);
    }
  inf_leave:
  do {
    strm->next_out = put;
    strm->avail_out = left;
    strm->next_in = next;
    strm->avail_in = have;
    state->hold = hold;
    state->bits = bits;
  } while (0);
  if (state->wsize || (out != strm->avail_out && state->mode < BAD && (state->mode < CHECK || flush != 4)))
    if (updatewindow(strm, strm->next_out, out - strm->avail_out)) {
      state->mode = MEM;
      return (-4);
    }
  in -= strm->avail_in;
  out -= strm->avail_out;
  strm->total_in += in;
  strm->total_out += out;
  state->total += out;
  if ((state->wrap & 4) && out)
    strm->adler = state->check = (state->flags ? crc32(state->check, strm->next_out - out, out) : adler32(state->check, strm->next_out - out, out));
  strm->data_type = (int)state->bits + (state->last ? 64 : 0) + (state->mode == TYPE ? 128 : 0) + (state->mode == LEN_ || state->mode == COPY_ ? 256 : 0);
  if (((in == 0 && out == 0) || flush == 4) && ret == 0)
    ret = (-5);
  return ret;
}

abbrev «inflate» := inflateTU_fn_inflate

#[unproved]
c_fn int inflateEnd(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (state->window != 0)
    (*((strm)->zfree))((strm)->opaque, (voidpf)(state->window));
  (*((strm)->zfree))((strm)->opaque, (voidpf)(strm->state));
  strm->state = 0;
  ;
  return 0;
}

def «inflateEnd» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateEnd where
  contract := inflateEndSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateEnd => «inflateEnd»

#[unproved]
c_fn int inflateGetDictionary(z_streamp strm, Bytef * dictionary, uInt * dictLength) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (state->whave && dictionary != 0) {
    memcpy(dictionary, state->window + state->wnext, state->whave - state->wnext);
    memcpy(dictionary + state->whave - state->wnext, state->window, state->wnext);
  }
  if (dictLength != 0)
    *dictLength = state->whave;
  return 0;
}

def «inflateGetDictionary» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateGetDictionary where
  contract := inflateGetDictionarySpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateGetDictionary => «inflateGetDictionary»

#[unproved]
c_fn int inflateSetDictionary(z_streamp strm, const Bytef * dictionary, uInt dictLength) {
  struct inflate_state * state;
  unsigned long dictid;
  int ret;
  if (inflateStateCheck(strm) || dictionary == 0)
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (state->wrap != 0 && state->mode != DICT)
    return (-2);
  if (state->mode == DICT) {
    dictid = adler32(0L, 0, 0);
    dictid = adler32(dictid, dictionary, dictLength);
    if (dictid != state->check)
      return (-3);
  }
  ret = updatewindow(strm, dictionary + dictLength, dictLength);
  if (ret) {
    state->mode = MEM;
    return (-4);
  }
  state->havedict = 1;
  ;
  return 0;
}

abbrev «inflateSetDictionary» := inflateTU_fn_inflateSetDictionary

#[unproved]
c_fn int inflateGetHeader(z_streamp strm, gz_headerp head) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if ((state->wrap & 2) == 0)
    return (-2);
  state->head = head;
  head->done = 0;
  return 0;
}

def «inflateGetHeader» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateGetHeader where
  contract := inflateGetHeaderSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateGetHeader => «inflateGetHeader»

#[unproved]
c_fn static unsigned int syncsearch(unsigned int * have, const unsigned char * buf, unsigned int len) {
  unsigned int got;
  unsigned int next;
  got = *have;
  next = 0;
  while (next < len && got < 4) {
    if ((int)(buf[next]) == (got < 2 ? 0 : 255))
      got++;
    else
      if (buf[next])
        got = 0;
      else
        got = 4 - got;
    next++;
  }
  *have = got;
  return next;
}

def «syncsearch» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_syncsearch where
  contract := syncsearchSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_syncsearch => «syncsearch»

#[unproved]
c_fn int inflateSync(z_streamp strm) {
  unsigned int len;
  int flags;
  unsigned long in;
  unsigned long out;
  unsigned char buf[4];
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (strm->avail_in == 0 && state->bits < 8)
    return (-5);
  if (state->mode != SYNC) {
    state->mode = SYNC;
    state->hold >>= state->bits & 7;
    state->bits -= state->bits & 7;
    len = 0;
    while (state->bits >= 8) {
      buf[len++] = (unsigned char)(state->hold);
      state->hold >>= 8;
      state->bits -= 8;
    }
    state->have = 0;
    syncsearch(&(state->have), buf, len);
  }
  len = syncsearch(&(state->have), strm->next_in, strm->avail_in);
  strm->avail_in -= len;
  if (len)
    strm->next_in += len;
  strm->total_in += len;
  if (state->have != 4)
    return (-3);
  flags = state->flags;
  in = strm->total_in;
  out = strm->total_out;
  inflateReset(strm);
  strm->total_in = in;
  strm->total_out = out;
  state->flags = flags;
  if (flags == -1)
    state->wrap = 0;
  else
    state->wrap &= ~4;
  if (state->wbits == 0) {
    if (state->window != 0) {
      (*((strm)->zfree))((strm)->opaque, (voidpf)(state->window));
      state->window = 0;
    }
    state->wbits = 15;
  }
  state->mode = TYPE;
  return 0;
}

abbrev «inflateSync» := inflateTU_fn_inflateSync

#[unproved]
c_fn int inflateSyncPoint(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  return state->mode == STORED && state->bits == 0;
}

def «inflateSyncPoint» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateSyncPoint where
  contract := inflateSyncPointSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateSyncPoint => «inflateSyncPoint»

#[unproved]
c_fn int inflateCopy(z_streamp dest, z_streamp source) {
  struct inflate_state * state;
  struct inflate_state * copy;
  unsigned char * window;
  if (dest == 0)
    return (-2);
  if (inflateStateCheck(source)) {
    dest->state = 0;
    return (-2);
  }
  state = (struct inflate_state *)source->state;
  copy = (struct inflate_state *)(*((source)->zalloc))((source)->opaque, (1), ((sizeof(struct inflate_state))));
  if (copy == 0) {
    dest->state = 0;
    return (-4);
  }
  memset(copy, 0, (sizeof(struct inflate_state)));
  window = 0;
  if (state->window != 0) {
    window = (unsigned char *)(*((source)->zalloc))((source)->opaque, (1U << state->wbits), ((sizeof(unsigned char))));
    if (window == 0) {
      (*((source)->zfree))((source)->opaque, (voidpf)(copy));
      dest->state = 0;
      return (-4);
    }
  }
  memcpy(dest, source, (sizeof(z_stream)));
  memcpy(copy, state, (sizeof(struct inflate_state)));
  copy->strm = dest;
  if (state->lencode == state->codes) {
    copy->lencode = copy->codes;
    copy->distcode = copy->codes + (state->distcode - state->codes);
  }
  copy->next = copy->codes + (state->next - state->codes);
  if (window != 0)
    memcpy(window, state->window, state->whave);
  copy->window = window;
  dest->state = (struct internal_state *)copy;
  return 0;
}

abbrev «inflateCopy» := inflateTU_fn_inflateCopy

#[unproved]
c_fn int inflateUndermine(z_streamp strm, int subvert) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  (void)subvert;
  state->sane = 1;
  return (-3);
}

def «inflateUndermine» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateUndermine where
  contract := inflateUndermineSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateUndermine => «inflateUndermine»

#[unproved]
c_fn int inflateValidate(z_streamp strm, int check) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (-2);
  state = (struct inflate_state *)strm->state;
  if (check && state->wrap)
    state->wrap |= 4;
  else
    state->wrap &= ~4;
  if (check && state->reqwrap)
    state->reqwrap |= 4;
  else
    state->reqwrap &= ~4;
  return 0;
}

def «inflateValidate» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateValidate where
  contract := inflateValidateSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateValidate => «inflateValidate»

#[unproved]
c_fn long inflateMark(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return -(1L << 16);
  state = (struct inflate_state *)strm->state;
  return (long)(((unsigned long)((long)state->back)) << 16) + (state->mode == COPY ? state->length : (state->mode == MATCH ? state->was - state->length : 0));
}

def «inflateMark» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateMark where
  contract := inflateMarkSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateMark => «inflateMark»

#[unproved]
c_fn unsigned long inflateCodesUsed(z_streamp strm) {
  struct inflate_state * state;
  if (inflateStateCheck(strm))
    return (unsigned long)-1;
  state = (struct inflate_state *)strm->state;
  return (unsigned long)(state->next - state->codes);
}

def «inflateCodesUsed» (tags : TypeEnv) : C99.ReviewedFunction inflateTU_fn_inflateCodesUsed where
  contract := inflateCodesUsedSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry inflateTU_fn_inflateCodesUsed => «inflateCodesUsed»

c_tu_end inflateTU

end Zlib.Code.Inflate

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

/-- The functions of `inflate.c` that have a spec so far. -/
def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("zcfree", ZutilSafety.zcfreeSpec),
  ("zcalloc", zcallocSpecU),
  (Zlib.Code.Inflate.«inflateStateCheck» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateResetKeep» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateReset» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateEnd» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateReset2» tags).tableEntry,
  (Zlib.Code.Inflate.«inflatePrime» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateSyncPoint» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateUndermine» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateValidate» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateGetHeader» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateMark» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateGetDictionary» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateCodesUsed» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateInit2_» tags).tableEntry,
  (Zlib.Code.Inflate.«inflateInit_» tags).tableEntry,
  (Zlib.Code.Inflate.«syncsearch» tags).tableEntry
]

/-- Functions of the table whose bodies are not verified here. `zcfree` and `zcalloc` are
verified in `Zlib.ZutilSafety` against the table of `zutil.c`; here they are assumptions
of `inflate_safety`. -/
def unproven : List String := ["zcfree", "zcalloc"]

/-- The spec table. -/
def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- What the proofs need to know about a program that links `inflate.c`. -/
structure Linked (prog : Prog) : Prop where
  inflateStateCheck : prog.fns "inflateStateCheck" = some inflateTU_fn_inflateStateCheck
  z_stream : HasLayout prog.tags (.structTy "z_stream_s") zstreamL
  inflate_state : HasLayout prog.tags (.structTy "inflate_state") inflateStateT
  inflateResetKeep : prog.fns "inflateResetKeep" = some inflateTU_fn_inflateResetKeep
  inflateReset : prog.fns "inflateReset" = some inflateTU_fn_inflateReset
  inflateEnd : prog.fns "inflateEnd" = some inflateTU_fn_inflateEnd
  inflateReset2 : prog.fns "inflateReset2" = some inflateTU_fn_inflateReset2
  inflatePrime : prog.fns "inflatePrime" = some inflateTU_fn_inflatePrime
  inflateSyncPoint : prog.fns "inflateSyncPoint" = some inflateTU_fn_inflateSyncPoint
  inflateUndermine : prog.fns "inflateUndermine" = some inflateTU_fn_inflateUndermine
  inflateValidate : prog.fns "inflateValidate" = some inflateTU_fn_inflateValidate
  inflateGetHeader : prog.fns "inflateGetHeader" = some inflateTU_fn_inflateGetHeader
  inflateMark : prog.fns "inflateMark" = some inflateTU_fn_inflateMark
  inflateGetDictionary : prog.fns "inflateGetDictionary" = some inflateTU_fn_inflateGetDictionary
  memcpy_proto : prog.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), size_t], false)
  inflateCodesUsed : prog.fns "inflateCodesUsed" = some inflateTU_fn_inflateCodesUsed
  code_size : sizeofTy prog.tags code = 4
  inflateInit2_ : prog.fns "inflateInit2_" = some inflateTU_fn_inflateInit2_
  inflateInit_ : prog.fns "inflateInit_" = some inflateTU_fn_inflateInit_
  init2_proto : prog.fnProtos "inflateInit2_" =
    some (.int .i32, [z_streamp, .int .i32, .ptr (.const_ (.int .i8)), .int .i32], false)
  syncsearch : prog.fns "syncsearch" = some inflateTU_fn_syncsearch
  zcalloc_proto : prog.fnProtos "zcalloc" = some (voidpf, [voidpf, .int .u32, .int .u32], false)
  zcfree_proto : prog.fnProtos "zcfree" = some (.void, [voidpf, voidpf], false)
  memset_proto : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, size_t], false)
  reset2_proto : prog.fnProtos "inflateReset2" = some (.int .i32, [z_streamp, .int .i32], false)
  z_stream_size : sizeofTy prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) = 112
  state_size : sizeofTy prog.tags (.structTy "inflate_state") = 8328
  gz_header : HasLayout prog.tags (.structTy "gz_header_s") gzHeaderL
  reset_proto : prog.fnProtos "inflateReset" = some (.int .i32, [z_streamp], false)
  check_proto : prog.fnProtos "inflateStateCheck" = some (.int .i32, [z_streamp], false)
  resetKeep_proto : prog.fnProtos "inflateResetKeep" = some (.int .i32, [z_streamp], false)
  fn_enum : ∀ x, x ∈ ["inflateStateCheck", "inflateResetKeep", "inflateReset", "memcpy",
      "zcalloc", "zcfree", "memset", "inflateReset2", "inflateInit2_"] →
    enumConst? prog.tags x = none
  fn_unbound : ∀ f x, x ∈ ["HEAD", "SYNC", "inflateStateCheck", "inflateResetKeep", "inflateReset",
      "STORED", "COPY", "MATCH", "DICT", "MEM", "TYPE", "memcpy",
      "zcalloc", "zcfree", "memset", "inflateReset2", "inflateInit2_"] →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none
  head : enumConst? prog.tags "HEAD" = some 16180
  sync : enumConst? prog.tags "SYNC" = some 16211
  stored : enumConst? prog.tags "STORED" = some 16193
  copy : enumConst? prog.tags "COPY" = some 16195
  matchc : enumConst? prog.tags "MATCH" = some 16204
  dict : enumConst? prog.tags "DICT" = some 16190
  mem : enumConst? prog.tags "MEM" = some 16210
  type : enumConst? prog.tags "TYPE" = some 16191
  unbound : ∀ x, x ∈ ["HEAD", "SYNC"] →
    (prog.fnStatics "inflateStateCheck" ++ prog.globalEnv).lookup x = none

set_option hygiene false in
/-- The call `inflateStateCheck(strm)` that every function of the file starts with: both
objects are lent to it. Expects the names the body proofs use (`b`, `sb`, `za`, `zf`,
`sp`, `md` and the `Checkable` facts `hst`, `hza`, `hzf`, `hsp`, `hmd`); leaves the
outcome as `hres`. -/
macro "inflate_check" : tactic => `(tactic| (
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (⟨b, sb, za, zf, .ptr sb 0, sp, md⟩ : StreamG) (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
    (fun _ hl _ => ⟨_, rfl, Or.inr ⟨rfl,
      FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hst, hza, hzf, trivial⟩),
      Or.inr ⟨rfl, FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hsp, hmd, trivial⟩)⟩⟩⟩)
  obtain ⟨_, ⟨rfl, hres⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)))

end Zlib.InflateSafety

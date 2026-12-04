import Nghttp3.Code.lib.«nghttp3_ringbuf.c»
import Nghttp3.Proof.PCMHelpers
import SepLogic.PCM

/-!
# `SepLogic.PCM` Proof of `lib/nghttp3_ringbuf.c` + `lib/nghttp3_mem.c` Allocator Bridge

Proves full memory safety and functional correctness for all 10 circular-buffer operations
of `lib/nghttp3_ringbuf.c` (plus internal helpers `ispow2`, `nghttp3_min_unsigned_long_int`,
`nghttp3_ringbuf_len`) and closes the `nghttp3_mem` allocator wrapper chain
(`default_malloc`, `default_free`, `nghttp3_mem_malloc`, `nghttp3_mem_free`):

1. Power-of-2 bitmask arithmetic (`IsPow2`, `bitmask_lt_of_pos`, `ispow2_body`).
2. `RingbufInv` (6-field struct + heap backing buffer + logical byte sequence `ringbufLogical`).
3. Read-only & mutation operations (`len`, `full`, `resize`, `pop_back`, `pop_front`,
   `get`, `push_front`, `push_back`).
4. Lifecycle & wrap-around growth (`free`, `init`, and `reserve` proving exact preservation
   of `ringbufLogical` across both contiguous 1-piece and wrapped 2-piece `memcpy`!).
5. Allocator bridge (`default_malloc`, `default_free`, `nghttp3_mem_malloc`, `nghttp3_mem_free`)
   instantiating `ngMemMallocSpec` / `ngMemFreeSpec` on `defaultMemPCM`.
-/

namespace Nghttp3.Proof.Ringbuf

open C99 Machine C99.Sem C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Ringbuf Nghttp3.Mem Nghttp3.Proof Nghttp3.Proof.PCM

/-! ## 1. Types, Struct Layout, and Power-of-2 Arithmetic -/

abbrev rbTy : CTy := .typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf")
abbrev u8rTy : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
abbrev sizeTy : CTy := .typedef "size_t" (.int .u64)

/-- Field layout witnesses for `struct nghttp3_ringbuf` (48 bytes, 8-byte aligned). -/
structure RingbufLayout (tags : TypeEnv) : Prop where
  hBuf   : fieldLayout? tags (.structTy "nghttp3_ringbuf") "buf" = some (0, .ptr u8rTy)
  hMem   : fieldLayout? tags (.structTy "nghttp3_ringbuf") "mem" = some (8, .ptr (.const_ ngMemTy))
  hNmemb : fieldLayout? tags (.structTy "nghttp3_ringbuf") "nmemb" = some (16, sizeTy)
  hSize  : fieldLayout? tags (.structTy "nghttp3_ringbuf") "size" = some (24, sizeTy)
  hFirst : fieldLayout? tags (.structTy "nghttp3_ringbuf") "first" = some (32, sizeTy)
  hLen   : fieldLayout? tags (.structTy "nghttp3_ringbuf") "len" = some (40, sizeTy)

theorem RingbufLayout.bufTy {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "buf" = some (0, .ptr u8rTy) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hBuf

theorem RingbufLayout.memTy {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "mem" = some (8, .ptr (.const_ ngMemTy)) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hMem

theorem RingbufLayout.nmembTy {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "nmemb" = some (16, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hNmemb

theorem RingbufLayout.sizeTy_fl {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "size" = some (24, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hSize

theorem RingbufLayout.firstTy {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "first" = some (32, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hFirst

theorem RingbufLayout.lenTy {tags : TypeEnv} (L : RingbufLayout tags) :
    fieldLayout? tags rbTy "len" = some (40, sizeTy) := by
  simpa [fieldLayout?, CTy.unqual, rbTy] using L.hLen

/-- Positive power of two predicate: `0 < n ∧ (n &&& (n - 1)) = 0`. -/
def IsPow2 (n : Nat) : Prop := 0 < n ∧ (n &&& (n - 1)) = 0

theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bitmask_lt_of_pos (x : BitVec 64) {n : Nat} (hn : 0 < n) (h64 : n < 2 ^ 64) :
    (x &&& (BitVec.ofNat 64 n - 1#64)).toNat < n := by
  have hsub : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
    rw [BitVec.toNat_sub, bv64_ofNat_toNat h64]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]; omega
  rw [BitVec.toNat_and, hsub]
  have hle : x.toNat &&& (n - 1) ≤ n - 1 := Nat.and_le_right
  omega

theorem bv64_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega),
      bv64_ofNat_toNat h, Nat.mod_eq_of_lt h]

theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_ofNat_toNat ha, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega)]
  omega

theorem bv64_mul_ofNat {a b : Nat} (h : a * b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_ofNat_toNat ha, bv64_ofNat_toNat hb, bv64_ofNat_toNat h, Nat.mod_eq_of_lt h]

theorem ispow2_bv_iff {n : BitVec 64} :
    (n ≠ 0#64 ∧ (n &&& (n - 1#64)) = 0#64) ↔ IsPow2 n.toNat := by
  constructor
  · rintro ⟨hne, hand⟩
    have hpos : 0 < n.toNat := by
      match h : n.toNat with
      | 0 => exact absurd (BitVec.eq_of_toNat_eq h) hne
      | _ + 1 => omega
    have hsub : (n - 1#64).toNat = n.toNat - 1 := by
      rw [BitVec.toNat_sub]
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have hlt := n.isLt
      rw [h1]; omega
    have hland : (n &&& (n - 1#64)).toNat = 0 := congrArg BitVec.toNat hand
    rw [BitVec.toNat_and, hsub] at hland
    exact ⟨hpos, hland⟩
  · rintro ⟨hpos, hand⟩
    refine ⟨fun h0 => by rw [h0] at hpos; simp at hpos, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have hsub : (n - 1#64).toNat = n.toNat - 1 := by
      rw [BitVec.toNat_sub]
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have hlt := n.isLt
      rw [h1]; omega
    rw [BitVec.toNat_and, hsub, hand]; rfl

theorem bitmask_nat_eq (x : BitVec 64) {n : Nat} (hn : 0 < n) (h64 : n < 2 ^ 64) :
    (x &&& (BitVec.ofNat 64 n - 1#64)).toNat = x.toNat &&& (n - 1) := by
  have hsub : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
    rw [BitVec.toNat_sub, bv64_ofNat_toNat h64]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [h1]; omega
  rw [BitVec.toNat_and, hsub]

/-- Logical byte sequence stored in the circular buffer (length `len * elemSize`). -/
def ringbufLogical (bufBytes : List MemByte) (nmemb elemSize first len : Nat) : List MemByte :=
  if first + len ≤ nmemb then
    (bufBytes.drop (first * elemSize)).take (len * elemSize)
  else
    bufBytes.drop (first * elemSize) ++ bufBytes.take ((len - (nmemb - first)) * elemSize)

/-- 6 typed writable fields of `struct nghttp3_ringbuf` at `(b, o)`. -/
def RingbufFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (bufV : Val) (memB : BlockId) (memO nmemb elemSize first len : Nat) : PProp :=
  PointsToRW tags b (o + 0) (.ptr u8rTy) bufV ∗
  PointsToRW tags b (o + 8) (.ptr (.const_ ngMemTy)) (.ptr memB (Int64.ofInt (memO : Int))) ∗
  PointsToRW tags b (o + 16) sizeTy (.int .u64 (BitVec.ofNat 64 nmemb)) ∗
  PointsToRW tags b (o + 24) sizeTy (.int .u64 (BitVec.ofNat 64 elemSize)) ∗
  PointsToRW tags b (o + 32) sizeTy (.int .u64 (BitVec.ofNat 64 first)) ∗
  PointsToRW tags b (o + 40) sizeTy (.int .u64 (BitVec.ofNat 64 len))

/-- Uninitialized 6 fields of `struct nghttp3_ringbuf` at `(b, o)` (precondition for `init`). -/
def RingbufFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  PointsToAny tags b (o + 0) (.ptr u8rTy) ∗
  PointsToAny tags b (o + 8) (.ptr (.const_ ngMemTy)) ∗
  PointsToAny tags b (o + 16) sizeTy ∗
  PointsToAny tags b (o + 24) sizeTy ∗
  PointsToAny tags b (o + 32) sizeTy ∗
  PointsToAny tags b (o + 40) sizeTy

/-- Pure well-formedness predicate for a ringbuf state. -/
def RingbufWF (rbO : Nat) (bmR : BlockMeta) (bufB? : Option (BlockId × BlockMeta))
    (nmemb elemSize first len : Nat) (bufBytes : List MemByte) : Prop :=
  bmR.perm = .rw ∧ (bmR.baseAddr.toNat + rbO) % 8 = 0 ∧
  rbO + 48 ≤ bmR.size ∧ rbO + 48 < ptrDiffLimit ∧
  len ≤ nmemb ∧ nmemb * elemSize < ptrDiffLimit ∧ elemSize < ptrDiffLimit ∧ nmemb < ptrDiffLimit ∧
  bufBytes.length = nmemb * elemSize ∧
  match bufB? with
  | none => nmemb = 0 ∧ first = 0 ∧ len = 0
  | some (_, bmBuf) =>
      IsPow2 nmemb ∧ first < nmemb ∧ bmBuf.perm = .rw ∧ bmBuf.size = nmemb * elemSize ∧ bmBuf.kind = .heap

/-- Backing buffer pointer value from `bufB?`. -/
def rbBufVal : Option (BlockId × BlockMeta) → Val
  | none => .null
  | some (bufB, _) => .ptr bufB 0

/-- Backing heap buffer spatial ownership from `bufB?`. -/
def RingbufBuf (bufB? : Option (BlockId × BlockMeta)) (nmemb elemSize : Nat) (bufBytes : List MemByte) : PProp :=
  match bufB? with
  | none => pemp
  | some (bufB, bmBuf) =>
      Dealloc bufB (nmemb * elemSize) .heap ∗ BlockInfo bufB bmBuf ∗ PointsToRaw bufB 0 Frac.full bufBytes

/-- Full PCM invariant for a valid `nghttp3_ringbuf` instance. -/
def RingbufInv (tags : TypeEnv) (memPred : BlockId → Nat → PProp)
    (rbB : BlockId) (rbO : Nat) (bmR : BlockMeta) (memB : BlockId) (memO : Nat)
    (bufB? : Option (BlockId × BlockMeta)) (nmemb elemSize first len : Nat)
    (bufBytes : List MemByte) : PProp :=
  ⌜RingbufWF rbO bmR bufB? nmemb elemSize first len bufBytes⌝ ∗
  BlockInfo rbB bmR ∗ memPred memB memO ∗
  RingbufFields tags rbB rbO (rbBufVal bufB?) memB memO nmemb elemSize first len ∗
  RingbufBuf bufB? nmemb elemSize bufBytes

/-! ## 2. Small PCM Stepping Helpers -/

private theorem pcmConseqRight {m : Mem} {A B C : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C) : PCMSt m (C ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans (psep_mono_left h))

private theorem pcmConseqRightSplit {m : Mem} {A B C1 C2 : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) (h : B ⊢ C1 ∗ C2) : PCMSt m (C1 ∗ C2 ∗ A) F :=
  hs.conseq ((psep_comm A B).mp.trans ((psep_mono_left h).trans (psep_assoc _ _ _).mp))

private theorem pcmDropLeft {m : Mem} {A B : PProp} {F : Heaplet}
    (hs : PCMSt m (A ∗ B) F) : PCMSt m B F :=
  (hs.conseq (psep_comm A B).mp).drop_right

/-- Extract liveness and block size from `Dealloc b sz k`. -/
theorem live_of_dealloc {m : Mem} {b : BlockId} {sz : Nat} {k : AllocKind}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz k ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz ∧ blk.kind = k := by
  obtain ⟨h, ⟨h1, h2, hc1, rfl, rfl, _⟩, hcF, hv⟩ := hs
  have hsub := ((Heaplet.ValidIn.op_iff hcF).mp hv).1
  have hv1 := ((Heaplet.ValidIn.op_iff hc1).mp hsub).1
  exact hv1.2.2 b sz k (by simp [Heaplet.deallocOnly])

theorem val_u64_congr {a b : BitVec 64} (h : a = b) : Val.int .u64 a = Val.int .u64 b :=
  congrArg (Val.int .u64) h

/-- Step `.ret (.lval b off sizeTy) (.incDecF op :: fs)` on a `PointsToRW` `size_t` field. -/
private theorem wp_incDec_size_field {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : IncDecOp} (b : BlockId) (off : Nat) (v : BitVec 64)
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .preDec)
    (hnomod : mods.conflicts b (Int64.ofInt (off : Int)) 8 = false)
    (hs : PCMSt m (PointsToRW prog.tags b off sizeTy (.int .u64 v) ∗ R) F)
    (hk : ∀ m',
      PCMSt m' (PointsToRW prog.tags b off sizeTy
          (.int .u64 (match op with | .preInc | .postInc => v + 1#64 | .preDec | .postDec => v - 1#64)) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .u64 (match op with
            | .preInc | .postInc => v + 1#64
            | .preDec | .postDec => v - 1#64)) sizeTy) fs)
          ctx (⟨b, Int64.ofInt (off : Int), 8⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (off : Int)) sizeTy) (.incDecF op :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hsz : sizeofTy prog.tags sizeTy = 8 :=
    sizeofTy_scalar prog.tags (rfl : scalarKind? sizeTy = some (.int .u64))
  have hread : readVal prog.tags m b (Int64.ofInt (off : Int)) sizeTy = some (.int .u64 v) :=
    PCMSt.readPointsToRW rfl hs
  rcases hop with rfl | rfl
  · have hbin : applyBinary cfg prog.tags m .add (.int .u64 v) sizeTy (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        some (.int .u64 (v + 1#64), .int .u64) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v.toNat : Int)).toNat : Int) +
        ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int))), CTy.int .u64) = _
      refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := rfl
      have h1b : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1]; simp only [BitVec.toNat_ofInt, BitVec.toNat_add, h1b]
      have hv := v.isLt; omega
    have henc : encodeTyped? sizeTy (.int .u64 (v + 1#64)) = some (Mem.encodeInt .u64 (v + 1#64)) := rfl
    obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
    refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [hsz, hnomod, Bool.not_false, guard_true, hread, hbin, hwr, bind, Option.bind, pure]
  · have hbin : applyBinary cfg prog.tags m .add (.int .u64 v) sizeTy (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
        some (.int .u64 (v - 1#64), .int .u64) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v.toNat : Int)).toNat : Int) +
        ((BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat : Int))), CTy.int .u64) = _
      refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 64 - 1 := rfl
      have h1b : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1]; simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, h1b]
      have hv := v.isLt; omega
    have henc : encodeTyped? sizeTy (.int .u64 (v - 1#64)) = some (Mem.encodeInt .u64 (v - 1#64)) := rfl
    obtain ⟨m', hwr, hs'⟩ := PCMSt.writePointsToRW hs rfl rfl henc
    refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [hsz, hnomod, Bool.not_false, guard_true, hread, hbin, hwr, bind, Option.bind, pure]

/-- Evaluate `evalPtrAdd` on a `uint8_t *` pointer `.ptr bufB 0` with offset `byteOff ≤ blk.size`. -/
theorem evalPtrAdd_u8_zero {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {bufB : BlockId} {blk : Block} {byteOff : Nat}
    (hb : m.blocks bufB = some blk) (hle : byteOff ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr bufB 0) u8rTy (byteOff : Int) =
      some (.ptr bufB (Int64.ofInt (byteOff : Int))) := by
  unfold evalPtrAdd
  by_cases h0 : byteOff = 0
  · subst h0
    have hz : Int64.ofInt ((0 : Nat) : Int) = 0 := rfl
    rw [hz]
    cases cfg.allowAddZeroAny <;> simp [hb]
  · have hne : ((byteOff : Int) == 0) = false := beq_false_of_ne (by omega)
    have hsz : sizeofTy tags u8rTy = 1 :=
      sizeofTy_scalar tags (rfl : scalarKind? u8rTy = some (.int .u8))
    have h0to : (0 : Int64).toInt = 0 := rfl
    simp only [hne, hb, hsz, h0to]
    have h1 : (0 : Int) + (byteOff : Int) * max 1 ((1 : Nat) : Int) = (byteOff : Int) := by
      have hm : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
      rw [hm]; omega
    rw [h1]
    simp [hle, guard_true, Option.bind]

private theorem applyBinary_nonptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {v1 v2 : Val} {t1 t2 : CTy} {k1 k2 : IntKind}
    (ht1 : t1.unqual = .int k1) (ht2 : t2.unqual = .int k2) :
    applyBinary cfg tags m op v1 t1 v2 t2 = evalIntBinary op v1 v2 := by
  unfold applyBinary
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Compact `u64` binary op step (`+`, `-`, `*`, `&`) producing exact `BitVec 64` with ZERO `usualArith` bloat! -/
theorem wp_u64_binop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : BinOp} {t1 t2 : CTy} {a b res : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (hop : (op = .add ∧ res = a + b) ∨ (op = .sub ∧ res = a - b) ∨
           (op = .mul ∧ res = a * b) ∨ (op = .bitAnd ∧ res = a &&& b))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 res) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 b) t2) (.binRhsF op (.int .u64 a) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hbin : applyBinary cfg prog.tags m op (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .u64 res, .int .u64) := by
    rw [applyBinary_nonptr ht1 ht2]
    have ha : BitVec.ofInt 64 (a.toNat : Int) = a := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have hb : BitVec.ofInt 64 (b.toNat : Int) = b := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := b.isLt; omega
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) +
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_add]; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) *
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_mul]; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (a.toNat : Int) &&& BitVec.ofInt 64 (b.toNat : Int)), CTy.int .u64) = _
      rw [ha, hb]
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-- Compact `u64 ± (1 : i32)` step producing exact `BitVec 64` with ZERO `usualArith` bloat! -/
theorem wp_u64_i32_1 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : BinOp} {t1 t2 : CTy} {a res : BitVec 64}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .i32)
    (hop : (op = .add ∧ res = a + 1#64) ∨ (op = .sub ∧ res = a - 1#64))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 res) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 1)) t2) (.binRhsF op (.int .u64 a) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hbin : applyBinary cfg prog.tags m op (.int .u64 a) t1 (.int .i32 (BitVec.ofInt 32 1)) t2 =
      some (.int .u64 res, .int .u64) := by
    rw [applyBinary_nonptr ht1 ht2]
    have ha : BitVec.ofInt 64 (a.toNat : Int) = a := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have h1a : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := rfl
    have h1c : (1#64 : BitVec 64).toNat = 1 := rfl
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) +
        ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int))), CTy.int .u64) = _
      rw [ha, h1a]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_add, h1c]; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int))), CTy.int .u64) = _
      rw [ha, h1a]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, h1c]; have := a.isLt; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-- Compact `u64` comparison step (`<`, `<=`, `>=`, `==`, `!=`) producing clean `if c then 1#32 else 0#32`! -/
theorem wp_u64_cmp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : BinOp} {t1 t2 : CTy} {a b : BitVec 64} {r : Bool}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (hop : (op = .lt ∧ r = decide (a.toNat < b.toNat)) ∨
           (op = .le ∧ r = decide (a.toNat ≤ b.toNat)) ∨
           (op = .ge ∧ r = decide (a.toNat ≥ b.toNat)) ∨
           (op = .eq ∧ r = decide (a = b)) ∨
           (op = .ne ∧ r = decide (a ≠ b)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 (if r then 1#32 else 0#32)) (.int .i32)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 b) t2) (.binRhsF op (.int .u64 a) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hbin : applyBinary cfg prog.tags m op (.int .u64 a) t1 (.int .u64 b) t2 =
      some (.int .i32 (if r then 1#32 else 0#32), .int .i32) := by
    rw [applyBinary_nonptr ht1 ht2]
    have ha : (BitVec.ofInt 64 (a.toNat : Int)).toNat = a.toNat := by
      simp only [BitVec.toNat_ofInt]; have := a.isLt; omega
    have hb : (BitVec.ofInt 64 (b.toNat : Int)).toNat = b.toNat := by
      simp only [BitVec.toNat_ofInt]; have := b.isLt; omega
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) <
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) then 1 else 0), CTy.int .i32) = _
      rw [ha, hb]; simp only [Int.ofNat_lt]; rfl
    · change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) ≤
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) then 1 else 0), CTy.int .i32) = _
      rw [ha, hb]; simp only [Int.ofNat_le]; rfl
    · change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) ≥
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) then 1 else 0), CTy.int .i32) = _
      rw [ha, hb]; simp only [ge_iff_le, Int.ofNat_le]; rfl
    · change some (Val.int .i32 (if (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) ==
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) then 1 else 0), CTy.int .i32) = _
      rw [ha, hb]
      have heq : (((a.toNat : Int) == (b.toNat : Int))) = decide (a = b) := by
        by_cases h : a = b
        · subst h; simp
        · have hne : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
          simp [h]; omega
      rw [heq]; rfl
    · change some (Val.int .i32 (if (((BitVec.ofInt 64 (a.toNat : Int)).toNat : Int) !=
        ((BitVec.ofInt 64 (b.toNat : Int)).toNat : Int)) then 1 else 0), CTy.int .i32) = _
      rw [ha, hb]
      have hne : (((a.toNat : Int) != (b.toNat : Int))) = decide (a ≠ b) := by
        by_cases h : a = b
        · subst h; simp
        · have hne' : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
          simp [h]; omega
      rw [hne]; rfl
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

/-- Zero-cost syntactic guard: fail immediately (without unfolding `WP`) if the top expression frame is `.binRhsF .bitAnd`. -/
local elab "not_at_bitAnd" : tactic => do
  let norm (e : Lean.Expr) := do return (← Lean.instantiateMVars e).consumeMData
  let ty ← norm (← (← Lean.Elab.Tactic.getMainGoal).getType)
  let args : Array Lean.Expr := ty.getAppArgs
  if h : 4 < args.size then
    let st ← norm (args[4]'h)
    let stArgs : Array Lean.Expr := st.getAppArgs
    if h2 : 0 < stArgs.size then
      let ctrl ← norm (stArgs[0]'h2)
      if ctrl.isAppOfArity ``C99.Sem.Control.expr 3 then
        let es ← norm (ctrl.getArg! 0)
        if es.isAppOfArity ``C99.Sem.ExprState.ret 2 then
          let fs ← norm (es.getArg! 1)
          if fs.isAppOfArity ``List.cons 3 then
            let fr ← norm (fs.getArg! 1)
            if fr.isAppOfArity ``C99.Sem.ExprFrame.binRhsF 3 then
              let op ← norm (fr.getArg! 0)
              if op.isConstOf ``C99.BinOp.bitAnd then
                throwError "stopped at bitAnd"

/-- Step one non-branching `WP` step, intercepting `u64` arithmetic (`+`, `-`, `*`, `± 1`)
before `pcm_step` so `usualArith` never bloats, and stopping BEFORE `.bitAnd` (in 0ms) so callers
can fold masks directly to compact `BitVec.ofNat 64 idx` (preventing `maybeAbstractInt`). -/
local macro "rb_step" : tactic => `(tactic| first
  | refine wp_u64_i32_1 rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  | refine wp_u64_i32_1 rfl rfl (Or.inr ⟨rfl, rfl⟩) ?_
  | refine wp_u64_binop rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  | refine wp_u64_binop rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
  | refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
  | (not_at_bitAnd; pcm_step))

/-- Repeat `rb_step` until a branch, call, `incDec`, `addrOf/index`, or return postcondition is reached. -/
local macro "rb_steps" : tactic => `(tactic| repeat rb_step)

/-- Step `&p[idx]` (`indexIdxF .lval` followed by `addrOfF`) for `p : uint8_t *` at offset `0`,
accepting any `u64` `BitVec` expression whose `.toNat` equals `byteOff`. -/
private theorem wp_addrOf_index_u8 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {bufB : BlockId} {blk : Block} {kIdx : IntKind} {bv : BitVec kIdx.bits} {byteOff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hkU64 : kIdx = .u64)
    (hb : m.blocks bufB = some blk)
    (hval : bv.toNat = byteOff)
    (hle : byteOff ≤ blk.size)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr bufB (Int64.ofInt (byteOff : Int))) (.ptr u8rTy)) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int kIdx bv) (.int kIdx))
          (.indexIdxF .lval (.ptr bufB 0) (.ptr u8rTy) :: .addrOfF :: fs)) ctx mods)
        env blks m os k) Φ := by
  subst hkU64
  have hva : valAsInt? (.int .u64 bv) = some (IntKind.u64, (byteOff : Int)) := by
    change some (IntKind.u64, (bv.toNat : Int)) = some (IntKind.u64, (byteOff : Int))
    rw [hval]
  have hpa := evalPtrAdd_u8_zero (cfg := cfg) (tags := prog.tags) hb hle
  refine WP.of_exprPure (by
    unfold stepExprPure; dsimp only
    simp only [CTy.unqual, hva, hpa, readPlace, bind, Option.bind, pure]; rfl) ?_
  exact WP.of_exprPure rfl hk

/-! ## 3. Helper Specs & Proofs: `ispow2`, `nghttp3_min_unsigned_long_int`, `len`, `full` -/

def ispow2Spec : PCMFnSpec where
  paramTys := [sizeTy]
  retTy := .int .i32
  ghost := BitVec 64 × Unit
  pre := fun g args => ⌜args = [.int .u64 g.1]⌝
  post := fun g _ rv =>
    ⌜rv = .int .i32 (if g.1 ≠ 0#64 ∧ (g.1 &&& (g.1 - 1#64)) = 0#64 then 1#32 else 0#32)⌝

theorem ispow2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ispow2" ringbufTU_fn_ispow2 ispow2Spec := by
  pcm_enter
  rcases _g with ⟨nv, _⟩
  dsimp only [ispow2Spec] at _hSt hk
  have ⟨hargs, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; injection ha1 with _ ha1'
  rw [ha1'] at _hSt
  by_cases h0 : nv = 0#64
  · subst h0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hk
    pcm_steps
  · have htruth : isTruthy (.int .u64 nv) = some true := by
      unfold isTruthy; simp only [Option.some.injEq, bne_iff_ne, ne_eq]
      exact fun h => h0 (BitVec.eq_of_toNat_eq h)
    by_cases hand : (nv &&& (nv - 1#64)) = 0#64
    · simp only [h0, hand, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hk
      refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
      pcm_step
      refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [htruth]; rfl) ?_
      refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      pcm_step; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      pcm_step; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      refine wp_u64_i32_1 rfl rfl (Or.inr ⟨rfl, rfl⟩) ?_
      refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hand.symm⟩))) ?_
      refine WP.of_exprPure (by dsimp only [stepExprPure, evalUnary, isTruthy]; rfl) ?_
      refine WP.of_exprPure (by dsimp only [stepExprPure, isTruthy]; rfl) ?_
      pcm_steps
    · simp only [h0, hand, ne_eq, not_false_eq_true, and_false, ↓reduceIte] at hk
      have hnz : (nv &&& (nv - 1#64)).toNat ≠ 0 := fun h => hand (BitVec.eq_of_toNat_eq h)
      refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
      pcm_step
      refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [htruth]; rfl) ?_
      refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      pcm_step; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      pcm_step; refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_
      refine wp_u64_i32_1 rfl rfl (Or.inr ⟨rfl, rfl⟩) ?_
      refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
      have hnot : evalUnary .logNot (.int .u64 (nv &&& (nv - 1#64))) =
          some (.int .i32 0#32, .int .i32) := by
        have hbeq : ((nv &&& (nv - 1#64)).toNat != 0) = true := bne_iff_ne.mpr hnz
        change some (Val.int .i32 (if ((nv &&& (nv - 1#64)).toNat != 0) then 0 else 1), CTy.int .i32) = _
        rw [hbeq]; rfl
      refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [hnot]; rfl) ?_
      refine WP.of_exprPure (by dsimp only [stepExprPure, isTruthy]; rfl) ?_
      pcm_steps

def minUlongSpec : PCMFnSpec where
  paramTys := [.int .u64, .int .u64]
  retTy := .int .u64
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    let (a, b) := g
    ⌜args = [.int .u64 a, .int .u64 b]⌝
  post := fun g _ rv =>
    let (a, b) := g
    ⌜rv = .int .u64 (if a.toNat < b.toNat then a else b)⌝

theorem min_ulong_body_at {sym : String} {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n sym
      ringbufTU_fn_nghttp3_min_unsigned_long_int minUlongSpec := by
  pcm_enter
  rcases _g with ⟨a, b⟩
  dsimp only [minUlongSpec] at _hSt hk
  have ⟨hargs, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1 ha23; injection ha1 with _ ha1'; injection ha23 with ha2; injection ha2 with _ ha2'
  rw [ha1', ha2'] at _hSt
  refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_; pcm_step; refine WP.of_exprPure rfl ?_; pcm_step
  refine wp_u64_cmp rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  by_cases hlt : a.toNat < b.toNat
  · simp only [hlt, decide_true, ↓reduceIte] at hk ⊢
    refine WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) ?_
    change WP prog cfg ext n (.running (.expr (.eval .rval (.var "a") []) _ _) _ _ _ _ _) _
    rb_steps
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    refine WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) ?_
    change WP prog cfg ext n (.running (.expr (.eval .rval (.var "b") []) _ _) _ _ _ _ _) _
    rb_steps

theorem min_ulong_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_long_int"
      ringbufTU_fn_nghttp3_min_unsigned_long_int minUlongSpec :=
  min_ulong_body_at

def ringbufLenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ rbTy)]
  retTy := sizeTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    let (rbB, rbO, q, len) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))] ∧ rbO + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)
  post := fun g _ rv =>
    let (rbB, rbO, q, len) := g
    ⌜rv = .int .u64 len⌝ ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)

theorem ringbuf_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_len"
      ringbufTU_fn_nghttp3_ringbuf_len (ringbufLenSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, q, len⟩
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hfl := L.lenTy
  pcm_steps

def ringbufFullSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ rbTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (rbB, rbO, q, nmemb, len) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))] ∧ rbO + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags rbB (rbO + 16) q sizeTy (.int .u64 nmemb) ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)
  post := fun g _ rv =>
    let (rbB, rbO, q, nmemb, len) := g
    ⌜rv = .int .i32 (if len = nmemb then 1#32 else 0#32)⌝ ∗
    PointsTo tags rbB (rbO + 16) q sizeTy (.int .u64 nmemb) ∗
    PointsTo tags rbB (rbO + 40) q sizeTy (.int .u64 len)

theorem ringbuf_full_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_full"
      ringbufTU_fn_nghttp3_ringbuf_full (ringbufFullSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, q, nmemb, len⟩
  dsimp only [ringbufFullSpec] at _hSt hk
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  have hflN := L.nmembTy; have hflL := L.lenTy
  refine WP.of_det rfl ?_; refine WP.of_det rfl ?_; refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_; pcm_step; pcm_step
  refine WP.of_exprPure rfl ?_; refine WP.of_exprPure rfl ?_; pcm_step; pcm_step
  refine wp_u64_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ?_
  by_cases heq : len = nmemb
  · subst heq
    simp only [decide_true, ↓reduceIte] at hk ⊢
    rb_steps
  · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    rb_steps

/-! ## 4. In-Place Operations: `resize`, `pop_back`, `pop_front`, `get`, `push_front`, `push_back` -/

def ringbufResizeSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy, sizeTy]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × Option (BlockId × BlockMeta) ×
    Nat × Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, newLen, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int)), .int .u64 (BitVec.ofNat 64 newLen)] ∧
      newLen ≤ nmemb⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, _, newLen, bufBytes) := g
    ⌜rv = .void⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first newLen bufBytes

theorem ringbuf_resize_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_resize"
      ringbufTU_fn_nghttp3_ringbuf_resize (ringbufResizeSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, newLen, bufBytes⟩
  have ⟨⟨hargs, hle⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; injection ha2 with _ ha2'
  subst ha1; rw [ha2'] at _hSt
  unfold RingbufInv RingbufFields at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hbufWF⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64l : newLen < 2 ^ 64 := by omega
  have hflN := L.nmembTy; have hflL := L.lenTy
  have hwf' : RingbufWF rbO bmR bufB? nmemb elemSize first newLen bufBytes := by
    refine ⟨hrw, hal, hsz, hlim, hle, hmulLim, hesLim, hnmLim, hblen, ?_⟩
    cases bufB? with
    | none => obtain ⟨rfl, rfl, _⟩ := hbufWF; exact ⟨rfl, rfl, by omega⟩
    | some _ => exact hbufWF
  -- Step `if (len <= rb->nmemb)` then `rb->len = len;`
  pcm_steps
  · unfold RingbufFields; pcm_cancel
  · exfalso
    simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
      bv64_ofNat_toNat h64n, bv64_ofNat_toNat h64l, hle] at _hbr

def ringbufPopBackSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × Option (BlockId × BlockMeta) ×
    Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))] ∧ 0 < len⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, bufBytes) := g
    ⌜rv = .void⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO bufB? nmemb elemSize first (len - 1) bufBytes

theorem ringbuf_pop_back_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_pop_back"
      ringbufTU_fn_nghttp3_ringbuf_pop_back (ringbufPopBackSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB?, nmemb, elemSize, first, len, bufBytes⟩
  have ⟨⟨hargs, hpos⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  unfold RingbufInv RingbufFields at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hbufWF⟩
  have h64l : len < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflL := L.lenTy
  have hwf' : RingbufWF rbO bmR bufB? nmemb elemSize first (len - 1) bufBytes := by
    refine ⟨hrw, hal, hsz, hlim, by omega, hmulLim, hesLim, hnmLim, hblen, ?_⟩
    cases bufB? with
    | none => obtain ⟨_, _, rfl⟩ := hbufWF; omega
    | some _ => exact hbufWF
  pcm_steps
  · -- Step `--rb->len;`
    have hsub1 : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) :=
      bv64_sub_ofNat (by omega) h64l
    refine wp_incDec_size_field rbB (rbO + 40) (BitVec.ofNat 64 len) (Or.inr rfl) rfl
      (by pcm_get_st) ?_
    intro m1 hSt1
    rw [hsub1] at hSt1
    have _hSt := hSt1
    pcm_steps
    unfold RingbufFields; pcm_cancel
  · exfalso
    have h0 : BitVec.ofNat 64 len ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [bv64_ofNat_toNat h64l] at this; simp at this; omega
    exact h0 _hbr

def ringbufPopFrontSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy]
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockId × BlockMeta ×
    Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))] ∧ 0 < len⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    let first' := (first + 1) &&& (nmemb - 1)
    ⌜rv = .void⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first' (len - 1) bufBytes

theorem ringbuf_pop_front_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_pop_front"
      ringbufTU_fn_nghttp3_ringbuf_pop_front (ringbufPopFrontSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes⟩
  have ⟨⟨hargs, hpos⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  unfold RingbufInv RingbufFields at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64l : len < 2 ^ 64 := by omega
  have h64f1 : first + 1 < 2 ^ 64 := by omega
  have hflN := L.nmembTy; have hflF := L.firstTy; have hflL := L.lenTy
  have hfirstLt' : (first + 1) &&& (nmemb - 1) < nmemb := by
    have hle : (first + 1) &&& (nmemb - 1) ≤ nmemb - 1 := Nat.and_le_right
    have := hpow.1; omega
  have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize ((first + 1) &&& (nmemb - 1)) (len - 1) bufBytes :=
    ⟨hrw, hal, hsz, hlim, by omega, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt', hbrw, hbsz, hbk⟩
  have hfirstEq : (BitVec.ofNat 64 first + 1#64) &&& (BitVec.ofNat 64 nmemb - 1#64) =
      BitVec.ofNat 64 ((first + 1) &&& (nmemb - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat h64f1, bitmask_nat_eq _ hpow.1 h64n, bv64_ofNat_toNat h64f1]
    have hle : (first + 1) &&& (nmemb - 1) ≤ nmemb - 1 := Nat.and_le_right
    rw [bv64_ofNat_toNat (by omega)]
  -- Step `rb->first = (rb->first + 1) & (rb->nmemb - 1)` folding `.bitAnd` directly to `BitVec.ofNat 64 first'`
  rb_steps
  refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hfirstEq.symm⟩))) ?_
  rb_steps
  -- Now at `--rb->len;`
  have hsub1Val : Val.int .u64 (BitVec.ofNat 64 len - 1#64) = Val.int .u64 (BitVec.ofNat 64 (len - 1)) :=
    val_u64_congr (bv64_sub_ofNat (by omega) h64l)
  refine wp_incDec_size_field rbB (rbO + 40) (BitVec.ofNat 64 len) (Or.inr rfl) rfl
    (by pcm_get_st) ?_
  intro m1 hSt1
  rw [hsub1Val] at hSt1
  have _hSt := hSt1
  rb_steps
  unfold RingbufFields; pcm_cancel

def ringbufGetSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy, sizeTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockId × BlockMeta ×
    Nat × Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, offset, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int)), .int .u64 (BitVec.ofNat 64 offset)] ∧
      offset < len⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, offset, bufBytes) := g
    let idx := (first + offset) &&& (nmemb - 1)
    ⌜rv = .ptr bufB (Int64.ofInt ((idx * elemSize : Nat) : Int)) ∧ idx < nmemb ∧
      idx * elemSize + elemSize ≤ nmemb * elemSize⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first len bufBytes

theorem ringbuf_get_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_get"
      ringbufTU_fn_nghttp3_ringbuf_get (ringbufGetSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, offset, bufBytes⟩
  have ⟨⟨hargs, hoffLt⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; injection ha2 with _ ha2'
  subst ha1; rw [ha2'] at _hSt
  unfold RingbufInv RingbufFields RingbufBuf rbBufVal at _hSt
  dsimp only at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64l : len < 2 ^ 64 := by omega
  have h64o : offset < 2 ^ 64 := by omega
  have h64fo : first + offset < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflB := L.bufTy; have hflN := L.nmembTy; have hflS := L.sizeTy_fl; have hflF := L.firstTy; have hflL := L.lenTy
  let idx := (first + offset) &&& (nmemb - 1)
  have hidxLt : idx < nmemb := by
    have hle : idx ≤ nmemb - 1 := Nat.and_le_right
    have := hpow.1; omega
  have hmulLe : idx * elemSize + elemSize ≤ nmemb * elemSize := by
    have h1 : idx + 1 ≤ nmemb := hidxLt
    have h2 := Nat.mul_le_mul_right elemSize h1
    rw [Nat.add_mul, Nat.one_mul] at h2; exact h2
  have hmul64 : idx * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize first len bufBytes :=
    ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
  have hidxEq : (BitVec.ofNat 64 first + BitVec.ofNat 64 offset) &&& (BitVec.ofNat 64 nmemb - 1#64) =
      BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat h64fo, bitmask_nat_eq _ hpow.1 h64n, bv64_ofNat_toNat h64fo]
    rw [bv64_ofNat_toNat (show idx < 2 ^ 64 by omega)]
  have hmulEq : BitVec.ofNat 64 idx * BitVec.ofNat 64 elemSize = BitVec.ofNat 64 (idx * elemSize) :=
    bv64_mul_ofNat hmul64 (by omega) (by have := ptrDiffLimit_val; omega)
  have hretP : Val.ptr bufB (Int64.ofInt ((idx * elemSize : Nat) : Int)) =
      Val.ptr bufB (Int64.ofInt ((idx * elemSize : Nat) : Int)) ∧
      idx < nmemb ∧ idx * elemSize + elemSize ≤ nmemb * elemSize := ⟨rfl, hidxLt, hmulLe⟩
  -- Step `if (offset < rb->len)`, `offset = (rb->first + offset) & (rb->nmemb - 1)`, `&rb->buf[offset * rb->size]`
  rb_steps
  · -- True branch (`offset < rb->len`): fold `.bitAnd` directly to `BitVec.ofNat 64 idx`!
    refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hidxEq.symm⟩))) ?_
    rb_steps
    have hbvToNat : (BitVec.ofNat 64 idx * BitVec.ofNat 64 elemSize).toNat = idx * elemSize := by
      rw [hmulEq, bv64_ofNat_toNat hmul64]
    obtain ⟨blkBuf, hbBuf, hszBuf, _⟩ := live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
    refine wp_addrOf_index_u8 rfl hbBuf (byteOff := idx * elemSize) hbvToNat (by omega) ?_
    rb_steps
    unfold RingbufFields RingbufBuf rbBufVal; dsimp only; pcm_cancel
  · exfalso
    simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
      bv64_ofNat_toNat h64l, bv64_ofNat_toNat h64o, hoffLt] at _hbr

def ringbufPushFrontSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockId × BlockMeta ×
    Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))]⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    let first' := ((BitVec.ofNat 64 first - 1#64) &&& (BitVec.ofNat 64 nmemb - 1#64)).toNat
    let len' := min nmemb (len + 1)
    ⌜rv = .ptr bufB (Int64.ofInt ((first' * elemSize : Nat) : Int)) ∧ first' < nmemb ∧
      first' * elemSize + elemSize ≤ nmemb * elemSize⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first' len' bufBytes

theorem ringbuf_push_front_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp)
    (hMinValid : PCMFnValid prog cfg ext n "nghttp3_min_unsigned_long_int" minUlongSpec)
    (hprotoMin : prog.fnProtos "nghttp3_min_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false))
    (hlookMin : (prog.fnStatics "nghttp3_ringbuf_push_front" ++ prog.globalEnv).lookup "nghttp3_min_unsigned_long_int" = none)
    (henumMin : enumConst? prog.tags "nghttp3_min_unsigned_long_int" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_push_front"
      ringbufTU_fn_nghttp3_ringbuf_push_front (ringbufPushFrontSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes⟩
  have ⟨hargs, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  unfold RingbufInv RingbufFields RingbufBuf rbBufVal at _hSt
  dsimp only at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64l : len < 2 ^ 64 := by omega
  have h64l1 : len + 1 < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflB := L.bufTy; have hflN := L.nmembTy; have hflS := L.sizeTy_fl; have hflF := L.firstTy; have hflL := L.lenTy
  let firstBV := (BitVec.ofNat 64 first - 1#64) &&& (BitVec.ofNat 64 nmemb - 1#64)
  let first' := firstBV.toNat
  have hfirstLt' : first' < nmemb := bitmask_lt_of_pos _ hpow.1 h64n
  have hmulLe : first' * elemSize + elemSize ≤ nmemb * elemSize := by
    have h1 := Nat.mul_le_mul_right elemSize (show first' + 1 ≤ nmemb by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hmul64 : first' * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hfirstEq : (BitVec.ofNat 64 first - 1#64) &&& (BitVec.ofNat 64 nmemb - 1#64) =
      BitVec.ofNat 64 first' := by
    apply BitVec.eq_of_toNat_eq; rw [bv64_ofNat_toNat (show first' < 2 ^ 64 by omega)]
  have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize first' (min nmemb (len + 1)) bufBytes :=
    ⟨hrw, hal, hsz, hlim, Nat.min_le_left _ _, hmulLim, hesLim, hnmLim, hblen,
     hpow, hfirstLt', hbrw, hbsz, hbk⟩
  have hretP : Val.ptr bufB (Int64.ofInt ((first' * elemSize : Nat) : Int)) =
      Val.ptr bufB (Int64.ofInt ((first' * elemSize : Nat) : Int)) ∧
      first' < nmemb ∧ first' * elemSize + elemSize ≤ nmemb * elemSize := ⟨rfl, hfirstLt', hmulLe⟩
  -- 1. Step `rb->first = (rb->first - 1) & (rb->nmemb - 1)` folding `.bitAnd` directly to `BitVec.ofNat 64 first'`
  rb_steps
  refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hfirstEq.symm⟩))) ?_
  rb_steps
  have hadd1v : Val.int .u64 (BitVec.ofNat 64 len + 1#64) = Val.int .u64 (BitVec.ofNat 64 (len + 1)) :=
    val_u64_congr (bv64_add_ofNat h64l1)
  rw [hadd1v]
  refine WP.call_args_pcm (S := minUlongSpec) (BitVec.ofNat 64 nmemb, BitVec.ofNat 64 (len + 1))
    hMinValid rfl ?_ (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
  · change some [Val.int .u64 (BitVec.ofInt 64 ((BitVec.ofNat 64 nmemb).toNat : Int)),
      Val.int .u64 (BitVec.ofInt 64 ((BitVec.ofNat 64 (len + 1)).toNat : Int))] = _
    apply Option.some_inj.mpr
    refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩
    · apply val_u64_congr; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; omega
    · apply val_u64_congr; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; omega
  intro rvMin m1 os1 hSt1Raw _
  dsimp only [minUlongSpec] at hSt1Raw
  obtain ⟨hrvMin, _hSt⟩ := hSt1Raw.elim_pure_left
  clear hSt1Raw; subst hrvMin
  have hminEq : (if (BitVec.ofNat 64 nmemb).toNat < (BitVec.ofNat 64 (len + 1)).toNat
      then BitVec.ofNat 64 nmemb else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (min nmemb (len + 1)) := by
    rw [bv64_ofNat_toNat h64n, bv64_ofNat_toNat h64l1]
    split <;> congr 1 <;> omega
  have hminVal : Val.int .u64 (if (BitVec.ofNat 64 nmemb).toNat < (BitVec.ofNat 64 (len + 1)).toNat
      then BitVec.ofNat 64 nmemb else BitVec.ofNat 64 (len + 1)) =
      Val.int .u64 (BitVec.ofNat 64 (min nmemb (len + 1))) := val_u64_congr hminEq
  rw [hminVal]
  -- 2. Write `rb->len`, then step to `&rb->buf[rb->first * rb->size]`
  rb_steps
  have hbvToNat : (BitVec.ofNat 64 first' * BitVec.ofNat 64 elemSize).toNat = first' * elemSize := by
    rw [bv64_mul_ofNat hmul64 (by omega) (by have := ptrDiffLimit_val; omega), bv64_ofNat_toNat hmul64]
  obtain ⟨blkBuf, hbBuf, hszBuf, _⟩ := live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
  refine wp_addrOf_index_u8 rfl hbBuf (byteOff := first' * elemSize) hbvToNat (by omega) ?_
  rb_steps
  unfold RingbufFields RingbufBuf rbBufVal; dsimp only; pcm_cancel

def ringbufPushBackSpec (tags : TypeEnv) (memPred : BlockId → Nat → PProp) : PCMFnSpec where
  paramTys := [.ptr rbTy]
  retTy := .ptr .void
  ghost := BlockId × Nat × BlockMeta × BlockId × Nat × BlockId × BlockMeta ×
    Nat × Nat × Nat × Nat × List MemByte
  pre := fun g args =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    ⌜args = [.ptr rbB (Int64.ofInt (rbO : Int))]⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first len bufBytes
  post := fun g _ rv =>
    let (rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes) := g
    let offset := (first + len) &&& (nmemb - 1)
    let first' := if len = nmemb then (first + 1) &&& (nmemb - 1) else first
    let len' := if len = nmemb then len else len + 1
    ⌜rv = .ptr bufB (Int64.ofInt ((offset * elemSize : Nat) : Int)) ∧ offset < nmemb ∧
      offset * elemSize + elemSize ≤ nmemb * elemSize⌝ ∗
    RingbufInv tags memPred rbB rbO bmR memB memO (some (bufB, bmBuf)) nmemb elemSize first' len' bufBytes

private theorem psep_rot_len {A B C D E F G H I J K : PProp} :
    A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗ J ∗ K ⊢
    B ∗ C ∗ (D ∗ E ∗ F ∗ G ∗ H ∗ A) ∗ I ∗ J ∗ K := by pcm_cancel

private theorem psep_rot_first {A B C D E F G H I J K : PProp} :
    A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H ∗ I ∗ J ∗ K ⊢
    B ∗ C ∗ (D ∗ E ∗ F ∗ G ∗ A ∗ H) ∗ I ∗ J ∗ K := by pcm_cancel

set_option maxHeartbeats 400000 in
theorem ringbuf_push_back_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RingbufLayout prog.tags) (memPred : BlockId → Nat → PProp) :
    PCMBodyValid prog cfg ext n "nghttp3_ringbuf_push_back"
      ringbufTU_fn_nghttp3_ringbuf_push_back (ringbufPushBackSpec prog.tags memPred) := by
  pcm_enter
  rcases _g with ⟨rbB, rbO, bmR, memB, memO, bufB, bmBuf, nmemb, elemSize, first, len, bufBytes⟩
  have ⟨hargs, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1; subst ha1
  unfold RingbufInv RingbufFields RingbufBuf rbBufVal at _hSt
  dsimp only at _hSt
  have ⟨hwf, _hSt⟩ := _hSt.elim_pure_sep_right
  rcases hwf with ⟨hrw, hal, hsz, hlim, hlenLe, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
  have h64n : nmemb < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64l : len < 2 ^ 64 := by omega
  have h64fl : first + len < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have h64f1 : first + 1 < 2 ^ 64 := by omega
  have hes64 : elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hflB := L.bufTy; have hflN := L.nmembTy; have hflS := L.sizeTy_fl; have hflF := L.firstTy; have hflL := L.lenTy
  let off := (first + len) &&& (nmemb - 1)
  have hoffLt : off < nmemb := by have hle : off ≤ nmemb - 1 := Nat.and_le_right; have := hpow.1; omega
  have hmulLe : off * elemSize + elemSize ≤ nmemb * elemSize := by
    have h1 := Nat.mul_le_mul_right elemSize (show off + 1 ≤ nmemb by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hmul64 : off * elemSize < 2 ^ 64 := by have := ptrDiffLimit_val; omega
  have hoffEq : (BitVec.ofNat 64 first + BitVec.ofNat 64 len) &&& (BitVec.ofNat 64 nmemb - 1#64) =
      BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat h64fl, bitmask_nat_eq _ hpow.1 h64n, bv64_ofNat_toNat h64fl]
    rw [bv64_ofNat_toNat (show off < 2 ^ 64 by omega)]
  have hmulEq : BitVec.ofNat 64 off * BitVec.ofNat 64 elemSize = BitVec.ofNat 64 (off * elemSize) :=
    bv64_mul_ofNat hmul64 (by omega) hes64
  have hretP : Val.ptr bufB (Int64.ofInt ((off * elemSize : Nat) : Int)) =
      Val.ptr bufB (Int64.ofInt ((off * elemSize : Nat) : Int)) ∧
      off < nmemb ∧ off * elemSize + elemSize ≤ nmemb * elemSize := ⟨rfl, hoffLt, hmulLe⟩
  -- Step `offset = ...` folding `.bitAnd` directly to `BitVec.ofNat 64 off`, then branch on `rb->len == rb->nmemb`
  rb_steps
  refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hoffEq.symm⟩))) ?_
  rb_steps
  · -- Branch `rb->len == rb->nmemb`: fold `(first + 1) & (nmemb - 1)` directly!
    have hEq : len = nmemb := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
        bv64_ofNat_toNat h64l, bv64_ofNat_toNat h64n] at _hbr
      omega
    dsimp only [ringbufPushBackSpec] at hk
    simp only [hEq, ↓reduceIte] at hk
    have hfirstLt' : (first + 1) &&& (nmemb - 1) < nmemb := by
      have hle : (first + 1) &&& (nmemb - 1) ≤ nmemb - 1 := Nat.and_le_right
      have := hpow.1; omega
    have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize
        ((first + 1) &&& (nmemb - 1)) nmemb bufBytes :=
      ⟨hrw, hal, hsz, hlim, Nat.le_refl _, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt', hbrw, hbsz, hbk⟩
    have hf1Eq : (BitVec.ofNat 64 first + 1#64) &&& (BitVec.ofNat 64 nmemb - 1#64) =
        BitVec.ofNat 64 ((first + 1) &&& (nmemb - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_ofNat h64f1, bitmask_nat_eq _ hpow.1 h64n, bv64_ofNat_toNat h64f1]
      have hle : (first + 1) &&& (nmemb - 1) ≤ nmemb - 1 := Nat.and_le_right
      rw [bv64_ofNat_toNat (by omega)]
    have hretP1 : Val.ptr bufB (Int64.ofInt ((off * elemSize : Nat) : Int)) =
        Val.ptr bufB (Int64.ofInt ((((first + nmemb) &&& (nmemb - 1)) * elemSize : Nat) : Int)) ∧
        (first + nmemb) &&& (nmemb - 1) < nmemb ∧
        ((first + nmemb) &&& (nmemb - 1)) * elemSize + elemSize ≤ nmemb * elemSize := by
      have hoffEq' : off = (first + nmemb) &&& (nmemb - 1) := by dsimp only [off]; rw [hEq]
      rw [← hoffEq']; exact ⟨rfl, hoffLt, hmulLe⟩
    rb_steps
    refine wp_u64_binop rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hf1Eq.symm⟩))) ?_
    rb_steps
    have hbvToNat : (BitVec.ofNat 64 off * BitVec.ofNat 64 elemSize).toNat = off * elemSize := by
      rw [hmulEq, bv64_ofNat_toNat hmul64]
    obtain ⟨blkBuf, hbBuf, hszBuf, _⟩ := live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
    refine wp_addrOf_index_u8 rfl hbBuf (byteOff := off * elemSize) hbvToNat (by omega) ?_
    rb_steps
    unfold RingbufFields RingbufBuf rbBufVal; dsimp only; rw [hEq]; exact psep_rot_first
  · -- Branch `rb->len != rb->nmemb`: step into `++rb->len`
    have hNe : len ≠ nmemb := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
        bv64_ofNat_toNat h64l, bv64_ofNat_toNat h64n] at _hbr
      omega
    dsimp only [ringbufPushBackSpec] at hk
    simp only [hNe, ↓reduceIte] at hk
    have hwf' : RingbufWF rbO bmR (some (bufB, bmBuf)) nmemb elemSize first (len + 1) bufBytes :=
      ⟨hrw, hal, hsz, hlim, by omega, hmulLim, hesLim, hnmLim, hblen, hpow, hfirstLt, hbrw, hbsz, hbk⟩
    have hretP2 : Val.ptr bufB (Int64.ofInt ((off * elemSize : Nat) : Int)) =
        Val.ptr bufB (Int64.ofInt ((((first + len) &&& (nmemb - 1)) * elemSize : Nat) : Int)) ∧
        (first + len) &&& (nmemb - 1) < nmemb ∧
        ((first + len) &&& (nmemb - 1)) * elemSize + elemSize ≤ nmemb * elemSize := hretP
    have hadd1Val : Val.int .u64 (BitVec.ofNat 64 len + 1#64) = Val.int .u64 (BitVec.ofNat 64 (len + 1)) :=
      val_u64_congr (bv64_add_ofNat (by omega))
    rb_steps
    refine wp_incDec_size_field rbB (rbO + 40) (BitVec.ofNat 64 len) (Or.inl rfl) rfl
      (by pcm_get_st) ?_
    intro m1 hSt1
    dsimp only at hSt1
    rw [hadd1Val] at hSt1
    have _hSt := hSt1
    rb_steps
    have hbvToNat : (BitVec.ofNat 64 off * BitVec.ofNat 64 elemSize).toNat = off * elemSize := by
      rw [hmulEq, bv64_ofNat_toNat hmul64]
    obtain ⟨blkBuf, hbBuf, hszBuf, _⟩ := live_of_dealloc (b := bufB) (sz := nmemb * elemSize) (k := .heap) (by pcm_get_st)
    refine wp_addrOf_index_u8 rfl hbBuf (byteOff := off * elemSize) hbvToNat (by omega) ?_
    rb_steps
    unfold RingbufFields RingbufBuf rbBufVal; dsimp only; exact psep_rot_len

end Nghttp3.Proof.Ringbuf

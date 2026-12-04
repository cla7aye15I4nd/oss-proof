import Nghttp3.Proof.Init
import Nghttp3.Proof.PCMHelpers
import SepLogic.PCM.AutoPCM

/-!
# Struct-By-Value Return Proof Unlocked by `C99/Semantics` 5-Gap Upgrade

Proves the public struct-by-value returning API in `Nghttp3.contractedFiles`:
- `nghttp3_rcbuf_get_buf` (`lib/nghttp3_rcbuf.c`, **PUBLIC `NGHTTP3_EXTERN`**):
  - Local brace-initializer `nghttp3_vec res = { rcbuf->base, rcbuf->len };`
  - Exact byte-level `.structVal` return (`rcbuf_get_buf_body_wpTerm`) for C callers
  - End-to-end top-level `callState` theorem (`rcbuf_get_buf_callState`) wired into `Goal.safety`
-/

namespace Nghttp3.Proof.StructReturn

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Spec Nghttp3.Lib.Rcbuf Nghttp3.Proof Nghttp3.Proof.PCM

abbrev vecTy : CTy := .typedef "nghttp3_vec" (.structTy "nghttp3_vec")
private abbrev sizeTy : CTy := .typedef "size_t" (.int .u64)

/-- Byte encoding of a pointer value (`null` or `ptr b off`) for 64-bit LP64 struct layout. -/
def encodePtrVal : Val → List MemByte
  | .null => Mem.encodeNull
  | .ptr b off => Mem.encodePtr b off
  | _ => []

private theorem encodePtrVal_len {v : Val} (hv : v = .null ∨ ∃ b off, v = .ptr b off) :
    (encodePtrVal v).length = 8 := by
  rcases hv with rfl | ⟨b, off, rfl⟩
  · decide
  · simp [encodePtrVal, Mem.encodePtr]

private theorem encodeInt_u64_len (v : BitVec IntKind.u64.bits) : (Mem.encodeInt .u64 v).length = 8 := by
  simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]

private theorem sizeofTy_ptr (tags : TypeEnv) (el : CTy) : sizeofTy tags (.ptr el) = 8 := by
  simp [sizeofTy]

private theorem alignofTy_ptr (tags : TypeEnv) (el : CTy) : alignofTy tags (.ptr el) = 8 := by
  simp [alignofTy]

private theorem readVal_ptr_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {el : CTy} {v : Val}
    (h : readVal tags m b off (.ptr el) = some v) :
    v = .null ∨ ∃ pb poff, v = .ptr pb poff := by
  unfold readVal at h
  simp only [CTy.unqual, bind, Option.bind] at h
  cases hmb : m.blocks b with
  | none => simp [hmb] at h
  | some blk =>
    simp only [hmb] at h
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal, guard, Alternative.failure] at h
    | true =>
      simp only [hal, guard, pure, Pure.pure, ↓reduceIte] at h
      cases hrb : m.readBytes b off 8 with
      | none => simp [hrb] at h
      | some bs =>
        simp only [hrb] at h
        cases hdp : Mem.decodePtr bs with
        | none => simp [hdp] at h
        | some pv =>
          simp only [hdp] at h
          cases pv with
          | null => cases h; exact Or.inl rfl
          | ptr pb poff => cases h; exact Or.inr ⟨pb, poff, rfl⟩
          | fnPtr _ => simp at h

private theorem readVal_u64_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hu : ty.unqual = .int .u64) (h : readVal tags m b off ty = some v) :
    ∃ lv : BitVec IntKind.u64.bits, v = .int .u64 lv := by
  unfold readVal at h
  rw [hu] at h
  simp only [CTy.intKind?, CTy.unqual, bind, Option.bind] at h
  cases hmb : m.blocks b with
  | none => simp [hmb] at h
  | some blk =>
    simp only [hmb] at h
    cases hal : Mem.isAligned blk off IntKind.u64.align with
    | false => simp [hal, guard, Alternative.failure] at h
    | true =>
      simp only [hal, guard, pure, Pure.pure, ↓reduceIte] at h
      cases hrb : m.readBytes b off IntKind.u64.bytes with
      | none => simp [hrb] at h
      | some bs =>
        simp only [hrb] at h
        cases hd : Mem.decodeInt .u64 bs with
        | none => simp [hd] at h
        | some lv => simp only [hd, Option.some.injEq] at h; exact ⟨lv, h.symm⟩

private theorem readVal_ptr_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {el : CTy} {v : Val}
    (h : readVal tags m b off (.ptr el) = some v) : ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | some blk => exact ⟨blk, rfl⟩
  | none => simp [CTy.unqual, hmb, bind, Option.bind] at h

private theorem readVal_u64_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (h : readVal tags m b off u64Ty = some v) : ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | some blk => exact ⟨blk, rfl⟩
  | none => simp [CTy.unqual, CTy.intKind?, hmb, bind, Option.bind] at h

private theorem readVal_eq_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b) :
    readVal tags m2 b off ty = readVal tags m1 b off ty := by
  unfold readVal
  cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]

private theorem alloc_fresh_ne {m m1 : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {base : UInt64} {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al}
    {hba : base.toNat % al = 0} {bid : BlockId}
    (halloc : m.alloc sz al perm kind base init hsz hal hba = (bid, m1))
    {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : b ≠ bid := by
  intro heq; subst heq
  unfold Mem.alloc at halloc; cases halloc
  rw [m.fresh m.nextBlock (Nat.le_refl _)] at hb; cases hb

private theorem alloc_blocks_ne {m m1 : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {base : UInt64} {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al}
    {hba : base.toNat % al = 0} {bid : BlockId}
    (halloc : m.alloc sz al perm kind base init hsz hal hba = (bid, m1))
    {b : BlockId} (hne : b ≠ bid) : m1.blocks b = m.blocks b := by
  unfold Mem.alloc at halloc; cases halloc; simp [hne]

private theorem writeVal_blocks_ne {m m1 : Mem} {bid : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hw : writeVal m bid off ty v = some m1) {b : BlockId} (hne : b ≠ bid) : m1.blocks b = m.blocks b := by
  obtain ⟨bs, hwb⟩ := writeVal_writeBytes hw
  exact writeBytes_blocks_ne hwb hne

private theorem writeBytes_some_of_blk {m : Mem} {bid : BlockId} {off : Int64} {bs : List MemByte} {blk : Block}
    (hb : m.blocks bid = some blk) (hp : blk.perm = .rw) (hin : Mem.inBounds blk off bs.length = true) :
    ∃ m', m.writeBytes bid off bs = some m' := by
  unfold Mem.writeBytes
  split
  · rename_i h; rw [hb] at h; cases h
  · rename_i blk' h; rw [hb] at h; injection h with h; subst h
    simp [hp, hin]

private theorem writeBytes_inv {m m1 : Mem} {bid : BlockId} {off : Int64} {bs : List MemByte}
    {blk : Block} (hb : m.blocks bid = some blk) (hw : m.writeBytes bid off bs = some m1) :
    blk.perm = .rw ∧ Mem.inBounds blk off bs.length = true ∧
    ∃ blk1, m1.blocks bid = some blk1 ∧ blk1.size = blk.size ∧ blk1.perm = blk.perm ∧
      blk1.kind = blk.kind ∧ blk1.baseAddr = blk.baseAddr ∧
      (∀ i, blk1.bytes i = if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
        then bs[i - off.toInt.toNat]?.getD .undef else blk.bytes i) := by
  unfold Mem.writeBytes at hw
  split at hw
  · cases hw
  · rename_i blk' hblk'
    rw [hb] at hblk'; injection hblk' with hblk'; subst hblk'
    split at hw
    · rename_i hcond
      cases hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨hcond.1, hcond.2, ⟨blk.size, blk.align, blk.perm, blk.kind, blk.baseAddr,
        fun i => if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + bs.length
          then bs[i - off.toInt.toNat]?.getD .undef else blk.bytes i,
        blk.sizeLt, blk.alignPos, blk.baseAligned⟩, by simp, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · cases hw

private theorem writeBytes_readBytes_self {m m1 : Mem} {bid : BlockId} {bs : List MemByte}
    {blk : Block} (hb : m.blocks bid = some blk)
    (hw : m.writeBytes bid 0 bs = some m1) :
    m1.readBytes bid 0 bs.length = some bs := by
  obtain ⟨_, hin, blk1, hblk1, hsz1, _, _, _, hbytes1⟩ := writeBytes_inv hb hw
  unfold Mem.readBytes
  have hin1 : Mem.inBounds blk1 0 bs.length = true := by unfold Mem.inBounds at hin ⊢; rwa [hsz1]
  simp only [hblk1, hin1, guard, pure, Pure.pure, bind, Option.bind, ↓reduceIte, Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi : i < bs.length := by simpa using hi1
    simp [Int64.toInt_zero, hbytes1, hi]

private theorem writeBytes_kind_eq {m m1 : Mem} {bid : BlockId} {off : Int64} {bs : List MemByte}
    {blk blk1 : Block} (hb : m.blocks bid = some blk) (hw : m.writeBytes bid off bs = some m1)
    (hb1 : m1.blocks bid = some blk1) : blk1.kind = blk.kind := by
  obtain ⟨_, _, blk', hblk', _, _, hkind', _, _⟩ := writeBytes_inv hb hw
  rw [hb1] at hblk'; injection hblk' with hblk'; subst hblk'; exact hkind'

private theorem writeVal_kind_eq {m m1 : Mem} {bid : BlockId} {off : Int64} {ty : CTy} {v : Val}
    {blk blk1 : Block} (hb : m.blocks bid = some blk) (hw : writeVal m bid off ty v = some m1)
    (hb1 : m1.blocks bid = some blk1) : blk1.kind = blk.kind := by
  obtain ⟨bs, hwb⟩ := writeVal_writeBytes hw
  exact writeBytes_kind_eq hb hwb hb1

private theorem freeStack_alloc_eq {m m1 m2 : Mem} {sz al : Nat} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0} {bid : BlockId}
    (halloc : m.alloc sz al .rw .stack base init hsz hal hba = (bid, m1))
    (hne : ∀ x, x ≠ bid → m2.blocks x = m1.blocks x)
    (hkind : ∀ blk, m2.blocks bid = some blk → blk.kind = .stack) :
    ∀ x, (m2.freeStack [bid]).blocks x = m.blocks x := by
  intro x
  unfold Mem.freeStack
  by_cases hx : x = bid
  · subst hx
    simp only [List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    unfold Mem.alloc at halloc; cases halloc
    cases hm2 : m2.blocks m.nextBlock with
    | none => exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
    | some blk =>
      have hk : blk.kind = .stack := hkind blk hm2
      dsimp only
      rw [hk]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (m.fresh m.nextBlock (Nat.le_refl _)).symm
  · have hbeq : (x == bid) = false := beq_false_of_ne hx
    simp only [List.contains_cons, List.contains_nil, hbeq, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact (hne x hx).trans (alloc_blocks_ne halloc hx)

private theorem freeStack_cons_eq {m : Mem} {b : BlockId} {bs : List BlockId} (x : BlockId) :
    (m.freeStack (b :: bs)).blocks x = ((m.freeStack [b]).freeStack bs).blocks x := by
  unfold Mem.freeStack
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  by_cases h1 : bs.contains x = true
  · by_cases h2 : (x == b) = true
    · simp only [h1, h2, Bool.or_true, ↓reduceIte]
      cases hmb : m.blocks x with
      | none => rfl
      | some blk => cases hk : blk.kind == .stack <;> simp [hk]
    · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem freeStack_blocks_congr {m1 m2 : Mem} {bs : List BlockId}
    (heq : ∀ x, m1.blocks x = m2.blocks x) (x : BlockId) :
    (m1.freeStack bs).blocks x = (m2.freeStack bs).blocks x := by
  unfold Mem.freeStack; simp [heq]

private theorem castVal_ptr_any {m : Mem} {ty : CTy} {el : CTy} {v : Val}
    (hu : ty.unqual = .ptr el) (hv : v = .null ∨ ∃ pb poff, v = .ptr pb poff) :
    castVal m ty v = some v := by
  unfold castVal; rw [hu]
  rcases hv with rfl | ⟨pb, poff, rfl⟩ <;> simp [CTy.isVoid, CTy.intKind?, CTy.unqual]

private theorem castVal_u64_any {m : Mem} {ty : CTy} (hu : ty.unqual = .int .u64) (v : BitVec 64) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, IntKind.signed, ofIntCast, Bool.false_eq_true,
    ↓reduceIte, Option.some.injEq]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]

private theorem spliceBytes_vec_base (baseBs : List MemByte) (hlen : baseBs.length = 8) :
    spliceBytes (List.replicate 16 (.byte 0)) 0 baseBs = some (baseBs ++ List.replicate 8 (.byte 0)) := by
  unfold spliceBytes
  simp only [List.length_replicate, hlen, Nat.zero_add, show (8 : Nat) ≤ 16 by decide, ↓reduceIte,
    List.take_zero, List.nil_append, List.drop_replicate]

private theorem spliceBytes_vec_len (baseBs lenBs : List MemByte)
    (hb : baseBs.length = 8) (hl : lenBs.length = 8) :
    spliceBytes (baseBs ++ List.replicate 8 (.byte 0)) 8 lenBs = some (baseBs ++ lenBs) := by
  unfold spliceBytes
  simp only [List.length_append, List.length_replicate, hb, hl, show 8 + 8 ≤ 8 + 8 by decide, ↓reduceIte,
    Option.some.injEq]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [List.drop_of_length_le (by simp [hb])]
  simp

private theorem alloc_writePtr_facts {tags : TypeEnv} {m mAl mWr : Mem} {bid : BlockId}
    {el : CTy} {bArg : BlockId} {oArg : Int64} {ba : UInt64}
    (hba : ba.toNat % 8 = 0)
    (halloc : m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba = (bid, mAl))
    (hwr : writeVal mAl bid 0 (.ptr el) (.ptr bArg oArg) = some mWr) :
    readVal tags mWr bid 0 (.ptr el) = some (.ptr bArg oArg) ∧
    (∃ blk, mWr.blocks bid = some blk) ∧
    (∀ x, x ≠ bid → mWr.blocks x = m.blocks x) ∧
    (∀ blk, mWr.blocks bid = some blk → blk.kind = .stack) := by
  let blk0 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hblk0 : mAl.blocks bid = some blk0 := by
    unfold Mem.alloc at halloc; cases halloc; simp [blk0]
  have hwr0 := hwr
  unfold writeVal at hwr0
  simp only [CTy.unqual, hblk0, bind, Option.bind, Mem.isAligned, blk0, Int64.toInt_zero, Int.toNat_zero,
    Nat.add_zero, hba, beq_self_eq_true, guard, pure, Pure.pure] at hwr0
  have hrb := writeBytes_readBytes_self hblk0 hwr0
  obtain ⟨_, _, blk1, hblk1, _, _, _, hba1, _⟩ := writeBytes_inv hblk0 hwr0
  refine ⟨?_, ⟨blk1, hblk1⟩, fun x hx => (writeVal_blocks_ne hwr hx).trans (alloc_blocks_ne halloc hx),
    fun blk hb => writeVal_kind_eq hblk0 hwr hb⟩
  unfold readVal
  simp only [CTy.unqual, hblk1, bind, Option.bind, Mem.isAligned, hba1, blk0, Int64.toInt_zero, Int.toNat_zero,
    Nat.add_zero, hba, beq_self_eq_true, guard, pure, Pure.pure]
  have hrb' : mWr.readBytes bid 0 8 = some (Mem.encodePtr bArg oArg) := by simpa [Mem.encodePtr] using hrb
  rw [hrb']; simp [decodePtr_encodePtr]

private theorem bv64_ofInt_toNat (v : BitVec 64) : BitVec.ofInt 64 v.toNat = v := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_ofInt_toNat_bits (v : BitVec IntKind.u64.bits) : BitVec.ofInt IntKind.u64.bits v.toNat = v := by
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  simp [IntKind.bits]; omega

private theorem int64_add_ofInt (a : Int64) (n : Nat) :
    a + Int64.ofInt (n : Int) = Int64.ofInt (a.toInt + (n : Int)) := by
  rw [Int64.ofInt_add, Int64.ofInt_toInt]

private theorem writeVal_alloc_ptr_some {m mAl : Mem} {bid : BlockId} {el : CTy} {bArg : BlockId} {oArg : Int64}
    {ba : UInt64} (hba : ba.toNat % 8 = 0)
    (halloc : m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba = (bid, mAl)) :
    ∃ mWr, writeVal mAl bid 0 (.ptr el) (.ptr bArg oArg) = some mWr := by
  let blk0 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hblk0 : mAl.blocks bid = some blk0 := by unfold Mem.alloc at halloc; cases halloc; simp [blk0]
  have hin : Mem.inBounds blk0 0 (Mem.encodePtr bArg oArg).length = true := by
    unfold Mem.inBounds; simp [blk0, Mem.encodePtr, Int64.toInt_zero]
  obtain ⟨mWr, hmWr⟩ := writeBytes_some_of_blk hblk0 rfl hin
  refine ⟨mWr, ?_⟩
  unfold writeVal
  simp [CTy.unqual, CTy.isConst, hblk0, blk0, Mem.isAligned, hba, Int64.toInt_zero, guard, pure, Pure.pure, hmWr]

private theorem writeVal_alloc_u64_some {m mAl : Mem} {bid : BlockId} {v : BitVec IntKind.u64.bits}
    {ba : UInt64} (hba : ba.toNat % 8 = 0)
    (halloc : m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba = (bid, mAl)) :
    ∃ mWr, writeVal mAl bid 0 u64Ty (.int .u64 v) = some mWr := by
  let blk0 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hblk0 : mAl.blocks bid = some blk0 := by unfold Mem.alloc at halloc; cases halloc; simp [blk0]
  have hin : Mem.inBounds blk0 0 (Mem.encodeInt .u64 v).length = true := by
    unfold Mem.inBounds; rw [encodeInt_u64_len]; simp [blk0, Int64.toInt_zero]
  obtain ⟨mWr, hmWr⟩ := writeBytes_some_of_blk hblk0 rfl hin
  refine ⟨mWr, ?_⟩
  unfold writeVal
  simp only [CTy.unqual, CTy.intKind?, CTy.isConst, hblk0, blk0, Mem.isAligned, hba, Int64.toInt_zero,
    Int.toNat_zero, Nat.add_zero, show IntKind.u64.align = 8 by decide, guard, pure, Pure.pure,
    bind, Option.bind, valAsInt?, IntKind.signed, Bool.false_eq_true, Bool.not_false,
    show (0 : Int) ≤ 0 by decide, show (8 : Nat) > 0 by decide, decide_true, Bool.and_self,
    beq_self_eq_true, ↓reduceIte]
  rw [bv64_ofInt_toNat_bits]; exact hmWr

private theorem alloc_writeU64_facts {tags : TypeEnv} {m mAl mWr : Mem} {bid : BlockId}
    {v : BitVec IntKind.u64.bits} {ba : UInt64}
    (hba : ba.toNat % 8 = 0)
    (halloc : m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba = (bid, mAl))
    (hwr : writeVal mAl bid 0 u64Ty (.int .u64 v) = some mWr) :
    readVal tags mWr bid 0 u64Ty = some (.int .u64 v) ∧
    (∃ blk, mWr.blocks bid = some blk) ∧
    (∀ x, x ≠ bid → mWr.blocks x = m.blocks x) ∧
    (∀ blk, mWr.blocks bid = some blk → blk.kind = .stack) := by
  let blk0 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hblk0 : mAl.blocks bid = some blk0 := by
    unfold Mem.alloc at halloc; cases halloc; simp [blk0]
  have hwr0 := hwr
  unfold writeVal at hwr0
  simp only [CTy.unqual, CTy.intKind?, CTy.isConst, hblk0, bind, Option.bind, Mem.isAligned, blk0,
    Int64.toInt_zero, Int.toNat_zero, Nat.add_zero, show IntKind.u64.align = 8 by decide,
    hba, beq_self_eq_true, guard, pure, Pure.pure, valAsInt?, IntKind.signed, Bool.false_eq_true,
    Bool.not_false, show (0 : Int) ≤ 0 by decide, show (8 : Nat) > 0 by decide, decide_true,
    Bool.and_self, ↓reduceIte] at hwr0
  rw [bv64_ofInt_toNat_bits] at hwr0
  have hrb := writeBytes_readBytes_self hblk0 hwr0
  obtain ⟨_, _, blk1, hblk1, _, _, _, hba1, _⟩ := writeBytes_inv hblk0 hwr0
  refine ⟨?_, ⟨blk1, hblk1⟩, fun x hx => (writeVal_blocks_ne hwr hx).trans (alloc_blocks_ne halloc hx),
    fun blk hb => writeVal_kind_eq hblk0 hwr hb⟩
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, hblk1, bind, Option.bind, Mem.isAligned, hba1, blk0,
    Int64.toInt_zero, Int.toNat_zero, Nat.add_zero, IntKind.align, IntKind.bytes, IntKind.bits,
    hba, beq_self_eq_true, guard, pure, Pure.pure, show (0 : Int) ≤ 0 by decide, show (64 / 8 : Nat) > 0 by decide,
    decide_true, Bool.and_self, ↓reduceIte]
  rw [show mWr.readBytes bid 0 (64 / 8) = some (Mem.encodeInt .u64 v) from by
    have hlen : (Mem.encodeInt .u64 v).length = 64 / 8 := encodeInt_u64_len v
    rw [← hlen]; exact hrb]
  dsimp only
  rw [decodeInt_encodeInt]

private theorem writePlace_structVal_alloc {tags : TypeEnv} {m m1 : Mem} {bid : BlockId}
    {ty : CTy} {bs : List MemByte} {base : UInt64} {al : Nat}
    {hsz : max 1 (sizeofTy tags ty) < ptrDiffLimit} {hal : 0 < max 1 al}
    {hba : base.toNat % max 1 al = 0}
    (halloc : m.alloc (max 1 (sizeofTy tags ty)) (max 1 al) .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1))
    (hszt : 0 < sizeofTy tags ty) (hlen : bs.length = sizeofTy tags ty) :
    ∃ m2, writePlace tags m1 bid 0 ty (.structVal bs ty) = some (.structVal bs ty, m2) ∧
      m2.readBytes bid 0 bs.length = some bs ∧
      (∀ x, x ≠ bid → m2.blocks x = m1.blocks x) ∧
      (∀ blk, m2.blocks bid = some blk → blk.kind = .stack) := by
  have hmax : max 1 (sizeofTy tags ty) = sizeofTy tags ty := Nat.max_eq_right hszt
  let blk0 : Block := ⟨sizeofTy tags ty, max 1 al, .rw, .stack, base, fun _ => .undef, hmax ▸ hsz, hal, hba⟩
  have hblk : m1.blocks bid = some blk0 := by
    unfold Mem.alloc at halloc; cases halloc; simp [blk0, hmax]
  have hin : Mem.inBounds blk0 0 bs.length = true := by
    unfold Mem.inBounds; simp [blk0, hlen, Int64.toInt_zero]
  obtain ⟨m2, hm2⟩ := writeBytes_some_of_blk hblk rfl hin
  refine ⟨m2, ?_, writeBytes_readBytes_self hblk hm2, fun x hx => writeBytes_blocks_ne hm2 hx,
    fun blk hbm => writeBytes_kind_eq hblk hm2 hbm⟩
  unfold writePlace
  simp [hlen, hm2]

private theorem writePlace_u64_alloc {tags : TypeEnv} {m m1 : Mem} {bid : BlockId}
    {v : BitVec IntKind.u64.bits} {base : UInt64} {t : CTy}
    {hsz : max 1 (sizeofTy tags u64Ty) < ptrDiffLimit} {hal : 0 < max 1 (alignofTy tags u64Ty)}
    {hba : base.toNat % max 1 (alignofTy tags u64Ty) = 0}
    (halloc : m.alloc (max 1 (sizeofTy tags u64Ty)) (max 1 (alignofTy tags u64Ty))
      .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1)) :
    ∃ m2, writePlace tags m1 bid 0 u64Ty.stripConst (.rval (.int .u64 v) t) =
        some (.rval (.int .u64 v) u64Ty.stripConst, m2) ∧
      readVal tags m2 bid 0 u64Ty = some (.int .u64 v) ∧
      (∀ x, x ≠ bid → m2.blocks x = m1.blocks x) ∧
      (∀ blk, m2.blocks bid = some blk → blk.kind = .stack) := by
  have hsz8 : sizeofTy tags u64Ty = 8 := by simp [sizeofTy, u64Ty, IntKind.bytes, IntKind.bits]
  have hal8 : alignofTy tags u64Ty = 8 := by simp [alignofTy, u64Ty, IntKind.align, IntKind.bytes, IntKind.bits]
  have hba8 : base.toNat % 8 = 0 := by simpa [hal8] using hba
  have halloc' : m.alloc 8 8 .rw .stack base (fun _ => .undef) (by decide) (by decide) hba8 = (bid, m1) := by
    simpa [hsz8, hal8] using halloc
  obtain ⟨m2, hwr⟩ := writeVal_alloc_u64_some (v := v) hba8 halloc'
  obtain ⟨hread, _, hne, hkind⟩ := alloc_writeU64_facts (tags := tags) hba8 halloc' hwr
  refine ⟨m2, ?_, hread, fun x hx => writeVal_blocks_ne hwr hx, hkind⟩
  unfold writePlace
  simp only [CTy.stripConst, CTy.unqual, bind, Option.bind,
    castVal_u64_any (ty := u64Ty) rfl v, hwr, pure, Pure.pure]

private theorem pushCallParams_cons_ptr {tags : TypeEnv} {m m' : Mem} {base : Nat → UInt64}
    {idx : Nat} {name : String} {el : CTy} {bArg : BlockId} {oArg : Int64}
    {rest : List (Param × Val)} {env env' : Env} {blks blks' : List BlockId}
    (h : pushCallParams tags m base idx ((⟨name, .ptr el⟩, .ptr bArg oArg) :: rest) env blks = some (env', blks', m')) :
    ∃ (hba : (base idx).toNat % 8 = 0) (mAl mWr : Mem),
      m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba = (m.nextBlock, mAl) ∧
      writeVal mAl m.nextBlock 0 (.ptr el) (.ptr bArg oArg) = some mWr ∧
      pushCallParams tags mWr base (idx + 1) rest ((name, m.nextBlock, .ptr el) :: env) (m.nextBlock :: blks) = some (env', blks', m') := by
  unfold pushCallParams at h
  simp only [sizeofTy_ptr, alignofTy_ptr, Nat.max_eq_right (show 1 ≤ 8 by decide),
    show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, ↓reduceDIte] at h
  split at h
  · rename_i hba
    let mAl := (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
    cases hw : writeVal mAl m.nextBlock 0 (.ptr el) (.ptr bArg oArg) with
    | none =>
      have : writeVal (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
          (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).1 0
          (CTy.ptr el).stripConst (.ptr bArg oArg) = none := hw
      rw [this] at h; cases h
    | some mWr =>
      have hw' : writeVal (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
          (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).1 0
          (CTy.ptr el).stripConst (.ptr bArg oArg) = some mWr := hw
      rw [hw'] at h
      exact ⟨hba, mAl, mWr, rfl, hw, h⟩
  · cases h

private theorem pushCallParams_cons_u64 {tags : TypeEnv} {m m' : Mem} {base : Nat → UInt64}
    {idx : Nat} {name : String} {v : BitVec IntKind.u64.bits}
    {rest : List (Param × Val)} {env env' : Env} {blks blks' : List BlockId}
    (h : pushCallParams tags m base idx ((⟨name, u64Ty⟩, .int .u64 v) :: rest) env blks = some (env', blks', m')) :
    ∃ (hba : (base idx).toNat % 8 = 0) (mAl mWr : Mem),
      m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba = (m.nextBlock, mAl) ∧
      writeVal mAl m.nextBlock 0 u64Ty (.int .u64 v) = some mWr ∧
      pushCallParams tags mWr base (idx + 1) rest ((name, m.nextBlock, u64Ty) :: env) (m.nextBlock :: blks) = some (env', blks', m') := by
  have hsz8 : sizeofTy tags u64Ty = 8 := by simp [sizeofTy, u64Ty, IntKind.bytes, IntKind.bits]
  have hal8 : alignofTy tags u64Ty = 8 := by simp [alignofTy, u64Ty, IntKind.align, IntKind.bytes, IntKind.bits]
  unfold pushCallParams at h
  simp only [hsz8, hal8, Nat.max_eq_right (show 1 ≤ 8 by decide),
    show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, ↓reduceDIte] at h
  split at h
  · rename_i hba
    let mAl := (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
    cases hw : writeVal mAl m.nextBlock 0 u64Ty (.int .u64 v) with
    | none =>
      have : writeVal (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
          (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).1 0
          u64Ty.stripConst (.int .u64 v) = none := hw
      rw [this] at h; cases h
    | some mWr =>
      have hw' : writeVal (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).2
          (m.alloc 8 8 .rw .stack (base idx) (fun _ => .undef) (by decide) (by decide) hba).1 0
          u64Ty.stripConst (.int .u64 v) = some mWr := hw
      rw [hw'] at h
      exact ⟨hba, mAl, mWr, rfl, hw, h⟩
  · cases h

/-! ## 1. `nghttp3_rcbuf_get_buf` (`lib/nghttp3_rcbuf.c`, Public API) -/

/-- Exact byte-level `WPTerm` proof of `nghttp3_rcbuf_get_buf` inside ANY `callFrame`
(both C callers receiving `.structVal resBytes vecTy` and top-level `callState`). -/
theorem rcbuf_get_buf_body_wpTerm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop}
    {rcB : BlockId} {rcOff : Int64} {baseV : Val} {lenV : BitVec IntKind.u64.bits}
    {m m1 : Mem} {os : OSState} {pB : BlockId} {base : Nat → UInt64}
    {env : Env} {blks : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    (hvec : prog.tags.lookup "nghttp3_vec" = some (.structDef [("base", .ptr u8Ty), ("len", sizeTy)]))
    (hszV : sizeofTy prog.tags vecTy = 16)
    (halV : alignofTy prog.tags vecTy = 8)
    (hflBase : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy))
    (hflLen : fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy))
    (hRBase : readVal prog.tags m rcB (Int64.ofInt (rcOff.toInt + (8 : Nat))) (.ptr u8sTy) = some baseV)
    (hRLen : readVal prog.tags m rcB (Int64.ofInt (rcOff.toInt + (16 : Nat))) sizeTy = some (.int .u64 lenV))
    (hpush : pushCallParams prog.tags m base 0
      [(⟨"rcbuf", .ptr (.const_ rcbufTy)⟩, .ptr rcB rcOff)]
      (prog.fnStatics "nghttp3_rcbuf_get_buf" ++ prog.globalEnv) [] =
      some ((("rcbuf", pB, .ptr (.const_ rcbufTy)) :: (prog.fnStatics "nghttp3_rcbuf_get_buf" ++ prog.globalEnv)), [pB], m1))
    (hk : ∀ mFinal, (∀ x, mFinal.blocks x = m.blocks x) →
      WPTerm prog cfg ext Q
        (.running (.expr (.ret (.structVal (encodePtrVal baseV ++ Mem.encodeInt .u64 lenV) vecTy) fs) ctx [])
          env blks mFinal os k)) :
    WPTerm prog cfg ext Q
      (.running (.stmt rcbufTU_fn_nghttp3_rcbuf_get_buf.body)
        (("rcbuf", pB, .ptr (.const_ rcbufTy)) :: (prog.fnStatics "nghttp3_rcbuf_get_buf" ++ prog.globalEnv))
        [pB] m1 os
        (.callFrame env blks vecTy rcbufTU_fn_nghttp3_rcbuf_get_buf.body fs ctx k)) := by
  obtain ⟨hba0, m0a, m1', hallocP, hwa, hpushNil⟩ := pushCallParams_cons_ptr hpush
  unfold pushCallParams at hpushNil
  injection hpushNil with hpushNil
  injection hpushNil with hEnv hBM
  injection hBM with hBlks hm1Eq
  injection hBlks with hpB _
  subst hpB hm1Eq
  obtain ⟨hRP, _, hneP, hkindP⟩ := alloc_writePtr_facts (tags := prog.tags) hba0 hallocP hwa
  have hrcNeP : rcB ≠ m.nextBlock := alloc_fresh_ne hallocP (readVal_ptr_blk hRBase).choose_spec
  have hRBase1 : readVal prog.tags m1' rcB (rcOff + 8) (.ptr u8sTy) = some baseV := by
    have h8 : rcOff + (8 : Int64) = Int64.ofInt (rcOff.toInt + (8 : Nat)) := by
      simp [Int64.ofInt_add]
    rw [h8, readVal_eq_of_blocks_eq (hneP rcB hrcNeP)]; exact hRBase
  have hRLen1 : readVal prog.tags m1' rcB (rcOff + 16) sizeTy = some (.int .u64 lenV) := by
    have h16 : rcOff + (16 : Int64) = Int64.ofInt (rcOff.toInt + (16 : Nat)) := by
      simp [Int64.ofInt_add]
    rw [h16, readVal_eq_of_blocks_eq (hneP rcB hrcNeP)]; exact hRLen
  have hbaseShape := readVal_ptr_shape hRBase
  have hflBaseC : fieldLayout? prog.tags (.const_ rcbufTy) "base" = some (8, .ptr u8sTy) := by
    simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflBase
  have hflLenC : fieldLayout? prog.tags (.const_ rcbufTy) "len" = some (16, sizeTy) := by
    simpa [fieldLayout?, CTy.unqual, rcbufTy] using hflLen
  have hflat : flattenInit prog.tags 0 vecTy
      (.list [.expr (.arrow (.var "rcbuf") "base"), .expr (.arrow (.var "rcbuf") "len")]) =
      some [(0, .ptr u8Ty, .inl (.arrow (.var "rcbuf") "base")),
            (8, sizeTy, .inl (.arrow (.var "rcbuf") "len"))] := by
    simp [flattenInit, flattenInitFields, nextInitMember, CTy.unqual, CTy.stripConst, vecTy, hvec,
      alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have hbaseBsLen := encodePtrVal_len hbaseShape
  have hlenBsLen := encodeInt_u64_len lenV
  have hencBase : encodeResBytes prog.tags m1' (List.replicate 16 (.byte 0)) 0 (.ptr u8Ty)
      (.rval baseV (.ptr u8sTy)) = some (encodePtrVal baseV ++ List.replicate 8 (.byte 0)) := by
    unfold encodeResBytes
    have hc : castVal m1' (.ptr u8Ty) baseV = some baseV := castVal_ptr_any (el := u8Ty) rfl hbaseShape
    simp only [CTy.unqual, bind, Option.bind, hc]
    rcases hbaseShape with rfl | ⟨pb, poff, rfl⟩
    · simpa [encodePtrVal] using spliceBytes_vec_base Mem.encodeNull (by decide)
    · simpa [encodePtrVal] using spliceBytes_vec_base (Mem.encodePtr pb poff) (by simp [Mem.encodePtr])
  have hencLen : encodeResBytes prog.tags m1' (encodePtrVal baseV ++ List.replicate 8 (.byte 0)) 8 sizeTy
      (.rval (.int .u64 lenV) (.int .u64)) = some (encodePtrVal baseV ++ Mem.encodeInt .u64 lenV) := by
    unfold encodeResBytes
    have hc : castVal m1' sizeTy (.int .u64 lenV) = some (.int .u64 lenV) := castVal_u64_any (ty := sizeTy) rfl lenV
    simp only [sizeTy, CTy.unqual, CTy.intKind?, bind, Option.bind, hc, valAsInt?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]
    rw [bv64_ofInt_toNat_bits]
    exact spliceBytes_vec_len (encodePtrVal baseV) (Mem.encodeInt .u64 lenV) hbaseBsLen hlenBsLen
  let resBs := encodePtrVal baseV ++ Mem.encodeInt .u64 lenV
  have hresLen : resBs.length = 16 := by simp [resBs, hbaseBsLen, hlenBsLen]
  dsimp only [rcbufTU_fn_nghttp3_rcbuf_get_buf]
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure
    simp only [hszV, hflat, bind, Option.bind, stepCompInit, Option.map, CTy.unqual, resolveDeclTy]
    rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure; simp [List.lookup, readPlace, ModSet.conflicts, CTy.unqual, CTy.decay, hRP]; rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure; simp [CTy.unqual, CTy.decay, hflBaseC, readPlace, ModSet.conflicts, hRBase1]; rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure
    have he := hencBase; simp only [List.replicate] at he
    simp [he, stepCompInit]; rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure; simp [List.lookup, readPlace, ModSet.conflicts, CTy.unqual, CTy.decay, hRP]; rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure; simp [CTy.unqual, CTy.decay, hflLenC, readPlace, ModSet.conflicts, hRLen1]; rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure
    have he := hencLen; simp only [List.replicate] at he
    simp [he, stepCompInit]; rfl) ?_
  have hszAlloc : max 1 (sizeofTy prog.tags vecTy) < ptrDiffLimit := by rw [hszV]; decide
  have halAlloc : 0 < max 1 (alignofTy prog.tags vecTy) := by rw [halV]; decide
  refine WPTerm.of_localDecl_some (by rfl) hszAlloc halAlloc ?_
  intro baseRes resB m2a hbaRes hallocRes
  obtain ⟨m2, hwrRes, hreadRes, hneRes, hkindRes⟩ :=
    writePlace_structVal_alloc (ty := vecTy) (bs := resBs) hallocRes (by rw [hszV]; decide) (by rw [hszV]; exact hresLen)
  refine ⟨.structVal resBs vecTy, m2, by simpa [CTy.stripConst] using hwrRes, ?_⟩
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet stepExprPure
    simp [List.lookup, readPlace, ModSet.conflicts, CTy.unqual, hszV,
      show m2.readBytes resB 0 16 = some resBs from hresLen ▸ hreadRes]; rfl) ?_
  refine WPTerm.of_det (by
    unfold stepDet
    simp [Cont.topRetTy, CTy.unqual, hszV, hresLen, unwindReturn]; rfl) ?_
  refine hk _ ?_
  intro x
  have hf1 : ∀ y, (m2.freeStack [resB]).blocks y = m1'.blocks y :=
    freeStack_alloc_eq hallocRes hneRes hkindRes
  rw [freeStack_blocks_congr hf1 x]
  exact freeStack_alloc_eq hallocP (fun y hy => writeVal_blocks_ne hwa hy) hkindP x

/-- Top-level `callState` safety + termination theorem for `nghttp3_rcbuf_get_buf`,
wired directly into `Rcbuf.rcbuf_calls` and `Nghttp3.Proof.safety`. -/
theorem rcbuf_get_buf_callState {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = nghttp3_rcbuf_get_buf_contract.paramTys.length)
    (_hty : ∀ ty v, (ty, v) ∈ nghttp3_rcbuf_get_buf_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : nghttp3_rcbuf_get_buf_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os nghttp3_rcbuf_get_buf_contract.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (nghttp3_rcbuf_get_buf_contract.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics nghttp3_rcbuf_get_buf_contract.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy nghttp3_rcbuf_get_buf_contract.retTy rv ∧
        nghttp3_rcbuf_get_buf_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (nghttp3_rcbuf_get_buf_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
  obtain ⟨hf, hp, hvec, hszV, halV, hflB, hflL⟩ := rcbuf_get_buf_link hi
  obtain ⟨hpreB, hpreL⟩ := hpre
  cases p with
  | ptr rcB rcOff =>
    unfold readField? at hpreB hpreL
    simp only [hflB, hflL, bind, Option.bind] at hpreB hpreL
    cases hRB : readVal prog.tags m rcB (Int64.ofInt (rcOff.toInt + (8 : Nat))) (.ptr u8sTy) with
    | none => rw [hRB] at hpreB; cases hpreB
    | some baseV =>
      cases hRL : readVal prog.tags m rcB (Int64.ofInt (rcOff.toInt + (16 : Nat))) sizeTy with
      | none => rw [hRL] at hpreL; cases hpreL
      | some lenVal =>
        obtain ⟨lenV, rfl⟩ := readVal_u64_shape (ty := sizeTy) rfl hRL
        have hcall : ∃ s, callState prog env m os "nghttp3_rcbuf_get_buf" [.ptr rcB rcOff] = some s := by
          unfold callState; rw [hp]; exact ⟨_, rfl⟩
        obtain ⟨s, hcall⟩ := hcall
        refine ⟨s, hcall, ?_⟩
        have hbaseShape := readVal_ptr_shape hRB
        have hresLen : (encodePtrVal baseV ++ Mem.encodeInt .u64 lenV).length = 16 := by
          rw [List.length_append, encodePtrVal_len hbaseShape, encodeInt_u64_len]
        have hwit : ∃ callEnv0 callBlks0 m0',
            pushCallParams prog.tags m (fun _ => 0) 0
              (rcbufTU_fn_nghttp3_rcbuf_get_buf.params.zip ([.ptr rcB rcOff].take rcbufTU_fn_nghttp3_rcbuf_get_buf.params.length))
              (prog.fnStatics "nghttp3_rcbuf_get_buf" ++ prog.globalEnv) [] = some (callEnv0, callBlks0, m0') := by
          unfold pushCallParams rcbufTU_fn_nghttp3_rcbuf_get_buf
          simp only [List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero, List.zip, List.zipWith,
            sizeofTy_ptr, alignofTy_ptr, Nat.max_eq_right (show 1 ≤ 8 by decide),
            show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide,
            UInt64.toNat_zero, Nat.zero_mod, ↓reduceDIte, CTy.stripConst]
          obtain ⟨m', hm'⟩ := writeVal_alloc_ptr_some (m := m) (el := .const_ rcbufTy) (bArg := rcB) (oArg := rcOff) (ba := 0) (by decide) rfl
          have hm'' : writeVal (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) (by decide) (by decide) (by decide)).2
              (m.alloc 8 8 .rw .stack 0 (fun _ => .undef) (by decide) (by decide) (by decide)).1 0
              (.ptr (.const_ rcbufTy)) (.ptr rcB rcOff) = some m' := hm'
          rw [hm'']; exact ⟨_, _, m', rfl⟩
        have hwt : WPTerm prog strict Libc.ExtStep (fun _ m' _ => ∀ x, m'.blocks x = m.blocks x) s := by
          unfold callState at hcall
          rw [hp] at hcall
          simp only [bind, Option.bind, pure, Pure.pure, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.map_nil, Option.some.injEq] at hcall
          subst hcall
          have hco : coerceCallArgs m (rcbufTU_fn_nghttp3_rcbuf_get_buf.params.map (·.ty)) false
              [(.ptr rcB rcOff, .void)] = some [.ptr rcB rcOff] := by
            unfold coerceCallArgs rcbufTU_fn_nghttp3_rcbuf_get_buf
            simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
          refine WPTerm.of_call_internal (fn := rcbufTU_fn_nghttp3_rcbuf_get_buf)
            (by rfl) hf (by decide +kernel) hco hwit ?_
          intro base callEnv callBlks m1 hpush
          have hpush0 : pushCallParams prog.tags m base 0
              [(⟨"rcbuf", .ptr (.const_ rcbufTy)⟩, .ptr rcB rcOff)]
              (prog.fnStatics "nghttp3_rcbuf_get_buf" ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) := hpush
          obtain ⟨hba0, m0a, m1', hallocP, hwa, hpushNil⟩ := pushCallParams_cons_ptr hpush0
          unfold pushCallParams at hpushNil
          injection hpushNil with hpushNil
          injection hpushNil with hEnvEq hBM
          injection hBM with hBlksEq hm1Eq
          subst hEnvEq hBlksEq hm1Eq
          refine rcbuf_get_buf_body_wpTerm hvec hszV halV hflB hflL hRB hRL hpush0 ?_
          intro mFinal hEq
          refine WPTerm.of_det (by
            unfold stepDet Cont.topRetTy
            simp only [CTy.unqual, hszV, hresLen, beq_self_eq_true, ↓reduceIte, unwindReturn]
            rfl) ?_
          refine WPTerm.returned ?_
          intro x
          simpa [Mem.freeStack] using hEq x
        refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
        have heq := hwt.post hstar
        refine ⟨fun h => absurd h (by decide), trivial, trivial,
          FramePreserved.of_unchanged (fun x _ => heq x),
          fun b blk hb hne hk => (heq b).trans (kept b blk hb hne hk)⟩
  | _ =>
    unfold readField? at hpreB
    simp at hpreB

end Nghttp3.Proof.StructReturn

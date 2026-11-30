import Zlib.Proof.Deflate.Api.Bound3
import Zlib.Proof.Deflate.Api.GetDict

/-!
# `deflateBound_z`, string-scan loops (`Zlib.Proof.DeflateApiBound4`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem strlenAt_step_bytef {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {len : Nat} (h : m.strlenAt b off = some len) :
    ∃ (blk : Block) (u : UInt8), m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat + len < blk.size ∧
      Sem.readVal tags m b off (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = some (.int .u8 (BitVec.ofNat 8 u.toNat)) ∧
      (len = 0 ↔ u = 0) ∧ (u ≠ 0 → m.strlenAt b (Int64.ofInt (off.toInt + 1)) = some (len - 1)) := by
  obtain ⟨blk, hb, h0, hlt, _⟩ := strlenAt_spec h
  have h1 := h; unfold Mem.strlenAt at h1; rw [hb] at h1; dsimp only [Bind.bind, Option.bind] at h1
  have hle_sz : off.toInt.toNat ≤ blk.size := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have hcond : (0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true := by rw [decide_eq_true h0, decide_eq_true hle_sz]; rfl
  rw [hcond] at h1
  change Mem.strlenAt.go blk off.toInt.toNat off.toInt.toNat = some len at h1
  rw [Mem.strlenAt.go] at h1
  split at h1
  · cases hcb : blk.bytes off.toInt.toNat with
    | undef | ptrFrag _ _ _ | fnFrag _ _ => rw [hcb] at h1; cases h1
    | byte u =>
      rw [hcb] at h1
      have hrv : Sem.readVal tags m b off (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = some (.int .u8 (BitVec.ofNat 8 u.toNat)) := by
        have hinb1 : Mem.inBounds blk off 1 = true := inBounds_iff.mpr ⟨h0, by change off.toInt.toNat + 1 ≤ blk.size; omega⟩
        have hrb : m.readBytes b off 1 = some [.byte u] := by
          rw [readBytes_of_bounds hb hinb1]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, hcb]
        have hal1 : Mem.isAligned blk off 1 = true := by simp [Mem.isAligned, h0, Nat.mod_one]
        unfold Sem.readVal
        simp only [CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, hb, hal1, guard_true, hrb,
          Mem.decodeInt, IntKind.bits, List.length_cons, List.length_nil, beq_self_eq_true,
          Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or, Bind.bind, Option.bind, Pure.pure]
      by_cases hu : u = 0
      · subst hu
        change some (off.toInt.toNat - off.toInt.toNat) = some len at h1
        rw [Nat.sub_self] at h1; injection h1 with h1
        exact ⟨blk, 0, hb, h0, hlt, hrv, ⟨fun _ => rfl, fun _ => h1.symm⟩, fun hne => False.elim (hne rfl)⟩
      · have hgo : Mem.strlenAt.go blk off.toInt.toNat (off.toInt.toNat + 1) = some len := by
          cases u with | ofBitVec bv => split at h1; (rename_i heq; exact False.elim (hu (by cases heq; rfl))); exact h1; cases h1
        have hlen_pos : 0 < len := by
          have hrec : ∀ k i l, blk.size - i = k → off.toInt.toNat < i → Mem.strlenAt.go blk off.toInt.toNat i = some l → 0 < l := fun k => by
            induction k with
            | zero => intro i l hk _ hg; rw [Mem.strlenAt.go] at hg; split at hg; omega; cases hg
            | succ k ih => intro i l hk hgt hg; rw [Mem.strlenAt.go] at hg; split at hg
                           · cases hbi : blk.bytes i with
                             | byte v => rw [hbi] at hg; split at hg; (cases hg; omega); exact ih (i + 1) l (by omega) (by omega) hg; cases hg
                             | _ => rw [hbi] at hg; cases hg
                           · omega
          exact hrec (blk.size - (off.toInt.toNat + 1)) (off.toInt.toNat + 1) len rfl (by omega) hgo
        have hshift : ∀ k i l, blk.size - i = k → off.toInt.toNat + 1 ≤ i → Mem.strlenAt.go blk off.toInt.toNat i = some l → Mem.strlenAt.go blk (off.toInt.toNat + 1) i = some (l - 1) := fun k => by
          induction k with
          | zero => intro i l hk _ hg; rw [Mem.strlenAt.go] at hg; split at hg; omega; cases hg
          | succ k ih => intro i l hk hge hg
                         rw [Mem.strlenAt.go] at hg ⊢; split at hg
                         · rename_i hi_lt; simp only [hi_lt, ↓reduceDIte]
                           cases hbi : blk.bytes i with
                           | byte v => rw [hbi] at hg; split at hg; (cases hg; rw [Nat.sub_add_eq]); exact ih (i + 1) l (by omega) (by omega) hg; cases hg
                           | _ => rw [hbi] at hg; cases hg
                         · omega
        have hoff1 : (Int64.ofInt (off.toInt + 1)).toInt = off.toInt + 1 := by
          have hlt_lim := Nat.lt_of_le_of_lt (by omega : off.toInt.toNat + 1 ≤ blk.size) blk.sizeLt
          have hlim : ptrDiffLimit = 2 ^ 63 := rfl; change (BitVec.ofInt 64 (off.toInt + 1)).toInt = off.toInt + 1
          rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        have hnat1 : (Int64.ofInt (off.toInt + 1)).toInt.toNat = off.toInt.toNat + 1 := by rw [hoff1]; omega
        refine ⟨blk, u, hb, h0, hlt, hrv, ⟨fun hz => by omega, fun hz => False.elim (hu hz)⟩, fun _ => ?_⟩
        have hc1 : (0 ≤ (Int64.ofInt (off.toInt + 1)).toInt && (Int64.ofInt (off.toInt + 1)).toInt.toNat ≤ blk.size) = true := by
          rw [hnat1, hoff1, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
        unfold Mem.strlenAt; rw [hb]; dsimp only [Bind.bind, Option.bind]; rw [hc1]
        change Mem.strlenAt.go blk (Int64.ofInt (off.toInt + 1)).toInt.toNat (Int64.ofInt (off.toInt + 1)).toInt.toNat = some (len - 1)
        rw [hnat1]; exact hshift (blk.size - (off.toInt.toNat + 1)) (off.toInt.toNat + 1) len rfl (Nat.le_refl _) hgo
  · rename_i hneg; exact False.elim (hneg (by omega))

def bzStrRegs (b : BlockId) (off : Int64) (W fl stl sl : BitVec IntKind.u64.bits) (stBid sb : BlockId)
    (soff : Int64) : RegEnv :=
  ("str", .ptr b off, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :: bzRegsW W fl stl sl stBid sb soff

set_option maxHeartbeats 4000000 in
theorem bzStrLoop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (k : ContPost) (mc : Mem) (os : OSState) (b : BlockId) (off : Int64) (len : Nat)
    (W0 fl stl sl : BitVec IntKind.u64.bits) (stBid sb : BlockId) (soff : Int64)
    (hlen : mc.strlenAt b off = some len)
    (hk : ∀ (b' : BlockId) (off' : Int64) (W' : BitVec IntKind.u64.bits),
      k.normal { regs := bzStrRegs b' off' W' fl stl sl stBid sb soff, stack := [], mem := mc, os := os }) :
    vcStmtGen true prog zlibPointerConfig (chkSpecs h userExt).toContracts gEnv
      (.typedef "z_size_t" (.int .u64)) k
      { regs := bzStrRegs b off W0 fl stl sl stBid sb soff, stack := [], mem := mc, os := os }
      (.doWhileLoop (.block [.expr (.incDec .postInc (.var "wraplen"))])
        (.deref (.incDec .postInc (.var "str"))) bzStrInv bzStrMeas) := by
  refine vcStmtGen_doWhileLoop_intro ?_ ?_
  · refine ⟨rfl, rfl, rfl, b, off, W0, ?_, ?_⟩
    · simp [bzStrRegs, bzRegsW, RegEnv.set]
    · simp [bzStrMeas, bzStrRegs, hlen]
  · rintro n ⟨r1, stk1, m1, os1⟩ ⟨hm, hos, hstk, b', off', w, hregs, hsl⟩
    dsimp only at hm hos hstk hregs hsl
    subst hm hos hstk hregs
    simp only [bzStrRegs, bzRegsW, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      decide_true, Bool.false_eq_true, ↓reduceIte]
    dapi_steps
    obtain ⟨blk, u, hb, h0, hlt, hrv, hiff, hnext⟩ := strlenAt_step_bytef (tags := prog.tags) hsl
    refine ⟨⟨_, rfl⟩, ?_⟩
    dapi_steps
    have hoffn : (off'.toInt.toNat : Int) = off'.toInt := Int.toNat_of_nonneg h0
    simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
      Bool.true_or, ↓reduceIte, Option.map]
    rw [evalPtrAdd_u8' (t := off'.toInt + 1) (sizeofTy_bytef _) hb
      (by rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from by decide]) (by omega) (by omega)]
    dapi_steps
    refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
    unfold vcReadDerefPlace
    dsimp only [CTy.unqual]
    refine ⟨rfl, ⟨blk, hb⟩, (fun _ h => by cases h), ?_⟩
    rw [hrv]
    dsimp only
    refine ⟨fun hne => ?_, fun _ => hk _ _ _⟩
    have hu : u ≠ 0 := by rintro rfl; exact hne rfl
    have hn0 : n ≠ 0 := fun hz => hu (hiff.mp hz)
    have hnx := hnext hu
    refine ⟨?_, rfl, rfl, rfl, b', Int64.ofInt (off'.toInt + 1), w + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 1).toInt, ?_, ?_⟩
    · simp only [bzStrMeas, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte, hnx, Option.getD_some]; omega
    · simp [RegEnv.set]
    · simp only [bzStrMeas, RegEnv.lookup_cons, beq_self_eq_true, ↓reduceIte, hnx, Option.getD_some]

end Zlib.Proof.DeflateApi

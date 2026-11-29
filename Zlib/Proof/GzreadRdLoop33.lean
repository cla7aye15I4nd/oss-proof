import Zlib.Proof.GzreadRdLoop32

/-! # `gz_read` loop: the facts after an arm (`GzrdAfterArm`) and the loop-head / exit facts after the
accounting (semantic part) (`Zlib.Proof.GzreadRdLoop33`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Facts after one of the arms copy / `COPY` / `GZIP`, before the accounting: the slot `n` holds `k`. -/
def GzrdAfterArm (strict : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (bb : BlockId)
    (boff : Int64) (len0 : BitVec 64) (bid : BlockId) (m2 : Mem) (os2 : OSState) (gw2 : GzWitness)
    (m1 : Mem) (os1 : OSState) (gz : BlockId)
    (m3 : Mem) (os3 : OSState) (gw3 : GzWitness) (got lenC : BitVec 64) (boffC : Int64) (k : BitVec 32) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m3 os3 gw3 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 (fun b => b = bb ∨ b = bid) m3 os3 gw3 ∧
  (∀ rb, os2.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os2.readBudget.isSome = true → os3.readBudget.isSome = true) ∧
  (GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m3 gw3) ∧
  (∃ x hv, readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some x ∧
    readNatField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "have" = some hv ∧
    x + k.toNat ≤ 2 ^ 63 - 1 ∧ x + k.toNat + hv ≤ 2 ^ 63 ∧
    (GzStateInv prog.tags gEnv m2 gw2 → x + k.toNat + hv ≤ 2 ^ 63 - 1)) ∧
  got.toNat + lenC.toNat = len0.toNat ∧ k.toNat ≤ lenC.toNat ∧ boffC.toInt = boff.toInt + got.toNat ∧
  (got.toNat + k.toNat = 0 ∨ Readable m3 (.ptr bb boff) (got.toNat + k.toNat)) ∧
  PreservesOutsideRange m2 m3 bb boff len0.toNat ∧
  Writable m3 (.ptr bb boffC) lenC.toNat ∧
  ¬ (bb ∈ gw3.ownedList ∨ bb = os3.errnoBlk ∨ os3.strerrorBlk = some bb ∨ bb = bid) ∧
  GzrdSlotOK m3 bid ∧ Sem.readVal prog.tags m3 bid 0 (.int .u32) = some (.int .u32 k) ∧
  readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gz_state" "skip" = some 0 ∧ gw3.gzBid = gz ∧
  (strict = true → (∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (k.toNat ≠ 0 ∨ (∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' < rb) ∨
      (gzrdReadPhase prog.tags m3 gz = 0 ∧ 1 ≤ gzrdReadPhase prog.tags m1 gz)))

theorem gzrdReadMeasN_lt2 {rb rb' L L' p p' : Nat} (hp : p' ≤ 2) (hle : rb' ≤ rb) (hLL : L' ≤ L)
    (hc : L' < L ∨ rb' < rb ∨ (p' = 0 ∧ 1 ≤ p)) : gzrdReadMeasN rb' L' p' < gzrdReadMeasN rb L p := by
  unfold gzrdReadMeasN
  have h1 := Nat.mul_le_mul_right (2 ^ 70) hle
  rcases hc with h | h | ⟨h0, h2⟩
  · omega
  · have := Nat.mul_le_mul_right (2 ^ 70) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · omega

theorem gzrd_bv_add_toNat {a : BitVec 64} {k : BitVec 32} (h : a.toNat + k.toNat < 2 ^ 64) :
    (a + BitVec.setWidth 64 k).toNat = a.toNat + k.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := k.isLt; omega : k.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt h]

theorem gzrd_bv_sub_toNat {a : BitVec 64} {k : BitVec 32} (h : k.toNat ≤ a.toNat) :
    (a - BitVec.setWidth 64 k).toNat = a.toNat - k.toNat := by
  have hk : (BitVec.setWidth 64 k).toNat = k.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
  rw [BitVec.toNat_sub_of_le (by show (BitVec.setWidth 64 k).toNat ≤ a.toNat; rw [hk]; exact h), hk]

end Zlib.Proof.GzreadRd

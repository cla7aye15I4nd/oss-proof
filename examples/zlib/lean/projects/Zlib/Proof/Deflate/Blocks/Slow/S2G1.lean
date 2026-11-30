import Zlib.Proof.Deflate.Blocks.Slow.S2V

/-!
# `deflate_slow` prev-match arm: frames to the insert loop's entry and the arm's `LocalEffect`
(`Zlib.Proof.DeflateBlocksSlowS2G1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- A `LocalEffect` with mutated blocks `A` (kept, metadata preserved), no allocation and no free. -/
theorem dbS2_localEffect_of {m m' : Mem} {os : OSState} {A : BlockId → Prop}
    (hn : m.nextBlock ≤ m'.nextBlock)
    (hoth : ∀ b, ¬ A b → m'.blocks b = m.blocks b)
    (hA : ∀ b blk, A b → m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk')
    (hAs : ∀ b, A b → (m.blocks b).isSome = true) :
    LocalEffect m m' os os [] A (fun _ => False) (fun _ => False) := by
  refine ⟨hn, rfl, fun b _ _ hnA _ => hoth b hnA, fun b blk hb hT _ => ?_, fun _ hf => False.elim hf,
    fun b blk hnone hsome => ?_⟩
  · rcases hT with hT | hA'
    · exact absurd hT (touchesBlock_nil b)
    · obtain ⟨blk', h1, h2⟩ := hA b blk hA' hb
      exact ⟨blk', h1, h2, fun hn' => absurd hA' hn'⟩
  · by_cases hb : A b
    · have := hAs b hb; rw [hnone] at this; cases this
    · rw [hoth b hb, hnone] at hsome; cases hsome

/-- Fields (outside `dbS2_L11`) from the loop-head memory `m` to the insert loop's entry memory `m9`. -/
theorem dbS2_frame9 {tags : TypeEnv} {m m3 m5 m6 m7 m8 m9 : Mem} {dw : DeflateWitness}
    {s0 : Block} {lc dc : Nat} {pbuf : BlockId} {P2 : Nat → Prop}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hlc : lc < 573) (hdc : dc < 61) (hs0 : m.blocks dw.stBid = some s0)
    (hfr : FastInsFrame m m3 dw)
    (hbm35 : BlkMut m3 m5 dw.stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)))
    (hbm56 : BlkMut m5 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)))
    (htbm : TwoBlkMut m6 m7 dw.stBid pbuf
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) P2)
    (hbm78 : BlkMut m7 m8 dw.stBid (fun i => 180 ≤ i ∧ i < 180 + 4))
    (hbm89 : BlkMut m8 m9 dw.stBid (fun i => 184 ≤ i ∧ i < 184 + 4)) :
    ∀ fld, fld ∉ dbS2_L11 →
      readField? tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
  intro fld hnf
  have hih : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
  obtain ⟨s3, hs3, _, _⟩ := hfr.2 s0 hs0
  obtain ⟨s5, hs5, _, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, _, _⟩ := htbm.blk1Rel s6 hs6
  obtain ⟨s8, hs8, _, _⟩ := hbm78.blkRel s7 hs7
  have u := fun (P : Nat → Prop) (hP : ∀ i, P i → dbS2_Mod lc dc i) => dbS2_untouched_mono hlc hdc hnf hP
  rw [hbm89.readField?_unchanged hok hcs hs8 (u (fun i => 184 ≤ i ∧ i < 184 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm78.readField?_unchanged hok hcs hs7 (u (fun i => 180 ≤ i ∧ i < 180 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    htbm.readField?1_unchanged hok hcs hs6 (u (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) (fun i h => by unfold dbS2_Mod; omega)),
    hbm56.readField?_unchanged hok hcs hs5 (u (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180))
      (fun i h => by unfold dbS2_Mod; omega)),
    hbm35.readField?_unchanged hok hcs hs3 (u (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164))
      (fun i h => by unfold dbS2_Mod; omega)),
    hfr.readField?_st hok hcs hs0 (fif_field_untouched hih)]

/-- `strstart` at the insert loop's entry memory `m9`. -/
theorem dbS2_ss9 {tags : TypeEnv} {m m3 m5 m6 m7 m8 m9 : Mem} {dw : DeflateWitness}
    {s0 : Block} {lc dc : Nat} {pbuf : BlockId} {P2 : Nat → Prop} {ty : CTy}
    (hs0 : m.blocks dw.stBid = some s0)
    (hfr : FastInsFrame m m3 dw)
    (hbm35 : BlkMut m3 m5 dw.stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)))
    (hbm56 : BlkMut m5 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)))
    (htbm : TwoBlkMut m6 m7 dw.stBid pbuf
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) P2)
    (hbm78 : BlkMut m7 m8 dw.stBid (fun i => 180 ≤ i ∧ i < 180 + 4))
    (hbm89 : BlkMut m8 m9 dw.stBid (fun i => 184 ≤ i ∧ i < 184 + 4))
    (hsz : sizeofTy tags ty = 4) :
    Sem.readVal tags m9 dw.stBid (Int64.ofNat 172) ty = Sem.readVal tags m dw.stBid (Int64.ofNat 172) ty := by
  obtain ⟨s3, hs3, _, _⟩ := hfr.2 s0 hs0
  obtain ⟨s5, hs5, _, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, _, _⟩ := htbm.blk1Rel s6 hs6
  obtain ⟨s8, hs8, _, _⟩ := hbm78.blkRel s7 hs7
  rw [hbm89.readVal_nat_unchanged hs8 (by omega) (fun j hj hP => by rw [hsz] at hj; omega),
    hbm78.readVal_nat_unchanged hs7 (by omega) (fun j hj hP => by rw [hsz] at hj; omega),
    htbm.readVal1_nat_unchanged hs6 (by omega) (fun j hj hP => by rw [hsz] at hj; omega),
    hbm56.readVal_nat_unchanged hs5 (by omega) (fun j hj hP => by rw [hsz] at hj; omega),
    hbm35.readVal_nat_unchanged hs3 (by omega) (fun j hj hP => by rw [hsz] at hj; omega),
    hfr.readVal_st hs0 (by omega) (fun j hj hP => by rw [hsz] at hj; omega)]

end Zlib.Proof

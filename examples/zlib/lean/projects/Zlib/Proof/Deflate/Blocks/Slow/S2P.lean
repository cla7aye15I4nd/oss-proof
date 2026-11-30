import Zlib.Proof.Deflate.Blocks.Slow.S2E
import Zlib.Proof.Deflate.Blocks.Slow.S2D

/-!
# `deflate_slow` prev-match arm: the state-block field frame of the whole arm (`Zlib.Proof.DeflateBlocksSlowS2P`)

From the loop-head memory `m` to the arm's exit memory `m12` (the optional `INSERT_STRING`, the
`prev_*` / `match_length` writes, the `longest_match` effect, the inline `_tr_tally_dist`, the `lookahead`
and `prev_length` writes, the insert loop, `match_available = 0`, `match_length = 2`, `strstart++`), every
`internal_state` field outside `dbS2_L11` reads the same (`dbS2_prevFrame`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- State-block bytes the slow prev-match arm may change. -/
def dbS2_Mod (lc dc : Nat) (i : Nat) : Prop :=
  (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 188) ∨ (5900 ≤ i ∧ i < 5904) ∨
    (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨ (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)

theorem dbS2_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ dbS2_L11) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (188 ≤ f.off) && decide (f.off + f.sz ≤ 212)) ||
      (decide (2748 ≤ f.off) && decide (f.off + f.sz ≤ 5900)) || decide (5904 ≤ f.off)) = true := by
  decide

theorem dbS2_untouched {fld : String} {lc dc : Nat} (hlc : lc < 573) (hdc : dc < 61) (hnf : fld ∉ dbS2_L11) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ dbS2_Mod lc dc (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbS2_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold dbS2_Mod at hmod
  rcases this with (((((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
  · exact hnf h
  all_goals omega

theorem dbS2_untouched_mono {fld : String} {lc dc : Nat} (hlc : lc < 573) (hdc : dc < 61) (hnf : fld ∉ dbS2_L11)
    {P : Nat → Prop} (hP : ∀ i, P i → dbS2_Mod lc dc i) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P (fd.off + j) :=
  fun fd hm hn j hj hp => dbS2_untouched hlc hdc hnf fd hm hn j hj (hP _ hp)

/-- The field frame of the slow prev-match arm. -/
theorem dbS2_prevFrame {tags : TypeEnv} {m m3 m5 m6 m7 m8 m9 m9' m10 m11 m12 : Mem} {dw : DeflateWitness}
    {s0 : Block} {lc dc : Nat} {hb pb pbuf : BlockId} {P2 : Nat → Prop}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hlc : lc < 573) (hdc : dc < 61) (hs0 : m.blocks dw.stBid = some s0)
    (hfr : m3 = m ∨ FastInsFrame m m3 dw)
    (hbm35 : BlkMut m3 m5 dw.stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)))
    (hbm56 : BlkMut m5 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)))
    (htbm : TwoBlkMut m6 m7 dw.stBid pbuf
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) P2)
    (hbm78 : BlkMut m7 m8 dw.stBid (fun i => 180 ≤ i ∧ i < 180 + 4))
    (hbm89 : BlkMut m8 m9 dw.stBid (fun i => 184 ≤ i ∧ i < 184 + 4))
    (hF : dbH2_Frame dw.stBid hb pb m9 m9')
    (hbm10 : BlkMut m9' m10 dw.stBid (fun i => 168 ≤ i ∧ i < 168 + 4))
    (hbm11 : BlkMut m10 m11 dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4))
    (hbm12 : BlkMut m11 m12 dw.stBid (fun i => 172 ≤ i ∧ i < 172 + 4)) :
    ∀ fld, fld ∉ dbS2_L11 →
      readField? tags m12 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
  intro fld hnf
  have hsubF : fld ∉ (["ins_h", "strstart", "prev_length"] : List String) := by
    intro h; apply hnf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  have hih : fld ≠ "ins_h" := fun e => hsubF (by rw [e]; decide)
  -- blocks along the chain and the first step
  have step3 : ∃ s3, m3.blocks dw.stBid = some s3 ∧
      readField? tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
    rcases hfr with rfl | hfr
    · exact ⟨s0, hs0, rfl⟩
    · obtain ⟨s3, hs3, _, _⟩ := hfr.2 s0 hs0
      exact ⟨s3, hs3, hfr.readField?_st hok hcs hs0 (fif_field_untouched hih)⟩
  obtain ⟨s3, hs3, e3⟩ := step3
  obtain ⟨s5, hs5, _, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, _, _⟩ := htbm.blk1Rel s6 hs6
  obtain ⟨s8, hs8, _, _⟩ := hbm78.blkRel s7 hs7
  obtain ⟨s9, hs9, _, _⟩ := hbm89.blkRel s8 hs8
  obtain ⟨s9', hs9', _, _⟩ := hF.2.2 s9 hs9
  obtain ⟨s10, hs10, _, _⟩ := hbm10.blkRel s9' hs9'
  obtain ⟨s11, hs11, _, _⟩ := hbm11.blkRel s10 hs10
  have u := fun (P : Nat → Prop) (hP : ∀ i, P i → dbS2_Mod lc dc i) => dbS2_untouched_mono hlc hdc hnf hP
  rw [hbm12.readField?_unchanged hok hcs hs11 (u (fun i => 172 ≤ i ∧ i < 172 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm11.readField?_unchanged hok hcs hs10 (u (fun i => 160 ≤ i ∧ i < 160 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm10.readField?_unchanged hok hcs hs9' (u (fun i => 168 ≤ i ∧ i < 168 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    dbS2_k_frame_readField hok hcs hF hs9 hsubF,
    hbm89.readField?_unchanged hok hcs hs8 (u (fun i => 184 ≤ i ∧ i < 184 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm78.readField?_unchanged hok hcs hs7 (u (fun i => 180 ≤ i ∧ i < 180 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    htbm.readField?1_unchanged hok hcs hs6 (u (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨ (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) (fun i h => by unfold dbS2_Mod; omega)),
    hbm56.readField?_unchanged hok hcs hs5 (u (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) (fun i h => by unfold dbS2_Mod; omega)),
    hbm35.readField?_unchanged hok hcs hs3 (u (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) (fun i h => by unfold dbS2_Mod; omega)), e3]

/-- The state-block byte frame of the slow prev-match arm (reads outside `dbS2_Mod`). -/
theorem dbS2_prevFrameRV {tags : TypeEnv} {m m3 m5 m6 m7 m8 m9 m9' m10 m11 m12 : Mem} {dw : DeflateWitness}
    {s0 : Block} {lc dc : Nat} {hb pb pbuf : BlockId} {P2 : Nat → Prop}
    (hs0 : m.blocks dw.stBid = some s0)
    (hfr : m3 = m ∨ FastInsFrame m m3 dw)
    (hbm35 : BlkMut m3 m5 dw.stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)))
    (hbm56 : BlkMut m5 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)))
    (htbm : TwoBlkMut m6 m7 dw.stBid pbuf
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) P2)
    (hbm78 : BlkMut m7 m8 dw.stBid (fun i => 180 ≤ i ∧ i < 180 + 4))
    (hbm89 : BlkMut m8 m9 dw.stBid (fun i => 184 ≤ i ∧ i < 184 + 4))
    (hF : dbH2_Frame dw.stBid hb pb m9 m9')
    (hbm10 : BlkMut m9' m10 dw.stBid (fun i => 168 ≤ i ∧ i < 168 + 4))
    (hbm11 : BlkMut m10 m11 dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4))
    (hbm12 : BlkMut m11 m12 dw.stBid (fun i => 172 ≤ i ∧ i < 172 + 4))
    {off : Nat} {ty : CTy} (hlt : off < 2 ^ 63)
    (hd : ∀ j < sizeofTy tags ty, ¬ dbS2_Mod lc dc (off + j)) :
    Sem.readVal tags m12 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m dw.stBid (Int64.ofNat off) ty := by
  have step3 : ∃ s3, m3.blocks dw.stBid = some s3 ∧
      Sem.readVal tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m dw.stBid (Int64.ofNat off) ty := by
    rcases hfr with rfl | hfr
    · exact ⟨s0, hs0, rfl⟩
    · obtain ⟨s3, hs3, _, _⟩ := hfr.2 s0 hs0
      exact ⟨s3, hs3, hfr.readVal_st hs0 hlt (fun j hj hP => hd j hj (Or.inl hP))⟩
  obtain ⟨s3, hs3, e3⟩ := step3
  obtain ⟨s5, hs5, _, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, _, _⟩ := htbm.blk1Rel s6 hs6
  obtain ⟨s8, hs8, _, _⟩ := hbm78.blkRel s7 hs7
  obtain ⟨s9, hs9, _, _⟩ := hbm89.blkRel s8 hs8
  obtain ⟨s9', hs9', _, _⟩ := hF.2.2 s9 hs9
  obtain ⟨s10, hs10, _, _⟩ := hbm10.blkRel s9' hs9'
  obtain ⟨s11, hs11, _, _⟩ := hbm11.blkRel s10 hs10
  obtain ⟨mV, hV, hVb⟩ := dbS2_k_frame_virt hF hs9
  have u : ∀ (P : Nat → Prop), (∀ i, P i → dbS2_Mod lc dc i) → ∀ j < sizeofTy tags ty, ¬ P (off + j) :=
    fun _ hP j hj hp => hd j hj (hP _ hp)
  rw [hbm12.readVal_nat_unchanged hs11 hlt (u (fun i => 172 ≤ i ∧ i < 172 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm11.readVal_nat_unchanged hs10 hlt (u (fun i => 160 ≤ i ∧ i < 160 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm10.readVal_nat_unchanged hs9' hlt (u (fun i => 168 ≤ i ∧ i < 168 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    ← readVal_eq_of_blocks_eq tags hVb,
    hV.readVal_nat_unchanged hs9 hlt (u dbH2_LoopMod (fun i h => by unfold dbS2_Mod dbH2_LoopMod at *; omega)),
    hbm89.readVal_nat_unchanged hs8 hlt (u (fun i => 184 ≤ i ∧ i < 184 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    hbm78.readVal_nat_unchanged hs7 hlt (u (fun i => 180 ≤ i ∧ i < 180 + 4) (fun i h => by unfold dbS2_Mod; omega)),
    htbm.readVal1_nat_unchanged hs6 hlt (u (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨ (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) (fun i h => by unfold dbS2_Mod; omega)),
    hbm56.readVal_nat_unchanged hs5 hlt (u (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) (fun i h => by unfold dbS2_Mod; omega)),
    hbm35.readVal_nat_unchanged hs3 hlt (u (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) (fun i h => by unfold dbS2_Mod; omega)), e3]

end Zlib.Proof

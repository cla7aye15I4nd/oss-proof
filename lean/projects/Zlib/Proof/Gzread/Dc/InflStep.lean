import Zlib.Proof.Gzread.Dc.InflInv
import Zlib.Proof.Gzread.Dc.Lib
import Zlib.Proof.Gzread.InflWitness

/-! # `gz_decomp` (2): the step precondition after `inflate` (`Zlib.Proof.GzreadDcInflStep`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_gzFile_m1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hI : InitLibzAllProps prog gEnv m0 os0)
    {m m1 : Mem} {os : OSState} {gz : BlockId} {blk : Block}
    (hpr : PreservesOutsideRange m m1 gz 136 112) (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
    (fld : String) :
    readField? prog.tags m1 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m (.ptr gz 0) "gzFile_s" fld := by
  obtain ⟨mA, hmA, hmAb⟩ := gzd_por_mut hpr (by decide)
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  rw [hdec] at hmA
  rw [readField?_congr_block prog.tags hmAb.symm,
    gzd_rf_mut hmA hb hne rfl (hI.base.prog_tags_eq ▸ gzFileSchemaComplete) (gzFileLayoutOK_of_init hI) (base := 0)
      (by decide) (by decide) (fun fd hmem _ => ?_)]
  have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 136)) = true := by decide
  have := List.all_eq_true.mp hall fd hmem
  simp only [decide_eq_true_eq] at this
  omega

theorem gzd_owned_win_sub {gw : GzWitness} {iw iw' : InflateWitness} (hst : gw.stream? = some (.inl iw))
    (hstid : iw'.stBid = iw.stBid) {b : BlockId}
    (hb : b ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList) :
    b ∈ gw.ownedList ∨ iw'.win? = some b := by
  rw [gzr_ownedList_split] at hb
  rcases List.mem_append.mp hb with h | h
  · left; rw [gzr_ownedList_split]; exact List.mem_append_left _ h
  · simp only [GzWitness.streamOwnedList, InflateWitness.ownedList, List.mem_cons, Option.mem_toList] at h
    rcases h with h | h
    · left; rw [gzr_ownedList_split, hst]
      exact List.mem_append_right _ (by simp [GzWitness.streamOwnedList, InflateWitness.ownedList, h, hstid])
    · exact Or.inr h

theorem gzd_head_null {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {iw : InflateWitness} {sz : Nat}
    (hinv : GzStateInvBase false true true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hst : gw.stream? = some (.inl iw)) :
    readField? tags m (.ptr iw.stBid 0) "inflate_state" "head" = some .null := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, iw0, _, _, _, _, hst0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩ := c14 ⟨hpos, rfl⟩
  rw [hst] at hst0; cases hst0
  exact hh

theorem gzd_ifhead_none {tags : TypeEnv} {m : Mem} {st : BlockId}
    (hh : readField? tags m (.ptr st 0) "inflate_state" "head" = some .null) (b : BlockId) :
    ¬ (∃ h, readField? tags m (.ptr st 0) "inflate_state" "head" = some h ∧ IfHeadBlk tags m h b) := by
  rintro ⟨h0, h1, h2⟩
  rw [hh] at h1; cases h1
  exact IfHeadBlk.not_null h2

theorem gzd_iw_head {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {iwA : InflateWitness} {sz : Nat}
    (hinv : GzStateInvBase false true true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hisiA : InflateStateInv tags gEnv m (.ptr gw.gzBid 136) iwA) :
    readField? tags m (.ptr iwA.stBid 0) "inflate_state" "head" = some .null := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, iw0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hiw0, _, hh, _⟩ := c14 ⟨hpos, rfl⟩
  have e := InflateStateInv.gzr_witness_unique hisiA hiw0
  subst e
  exact hh

end Zlib.Proof.GzreadDc

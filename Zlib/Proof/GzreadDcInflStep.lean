import Zlib.Proof.GzreadDcInflInv
import Zlib.Proof.GzreadLookResetTail
import Zlib.Proof.GzreadInflWitness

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
  obtain ⟨mA, hmA, hmAb⟩ := gzr_por_mut hpr (by decide)
  have hdec : (136 : Int64).toInt.toNat = 136 := by decide
  rw [hdec] at hmA
  rw [readField?_congr_block prog.tags hmAb.symm,
    gzr_rf_mut hmA hb hne rfl (hI.base.prog_tags_eq ▸ gzFileSchemaComplete) (gzFileLayoutOK_of_init hI) (base := 0)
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

end Zlib.Proof.GzreadDc

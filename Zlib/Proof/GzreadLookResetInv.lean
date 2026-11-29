import Zlib.Proof.GzreadWitnessUnique
import Zlib.Proof.GzreadLookInvS0

/-! # `gz_state` invariant after `inflateReset; how = GZIP; junk = …; direct = 0;`
(`Zlib.Proof.GzreadLookResetInv`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_ownedList_reset_nodup {gw : GzWitness} {iw iw' : InflateWitness} (hnd : gw.ownedList.Nodup)
    (hst : gw.stream? = some (.inl iw)) (hstid : iw'.stBid = iw.stBid) (hwin : iw'.win? = iw.win? ∨ iw'.win? = none) :
    ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList.Nodup := by
  rcases iw with ⟨st, w⟩; rcases iw' with ⟨st', w'⟩
  dsimp only at hstid hwin; subst hstid
  rcases hwin with rfl | rfl
  · rw [← hst]; exact hnd
  · simp only [GzWitness.ownedList, GzWitness.streamOwnedList, InflateWitness.ownedList, hst, Option.toList_none,
      List.append_nil] at hnd ⊢
    refine hnd.sublist ?_
    simp only [List.cons_append, List.append_assoc]
    exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append_left (List.Sublist.append_left
      (List.Sublist.append_left (List.Sublist.cons₂ _ (List.nil_sublist _)) _) _) _))

end Zlib.Proof.Gzread

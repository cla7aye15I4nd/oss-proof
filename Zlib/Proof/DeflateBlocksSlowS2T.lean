import Zlib.Proof.DeflateBlocksSlowS2S
import Zlib.Proof.DeflateBlocksSlowS2Fin

/-!
# `deflate_slow` lazy-literal arm: the state after the relaxed flush callees (`Zlib.Proof.DeflateBlocksSlowS2T`)

`dbS2_maFlushRest_holds : dbS2_MaFlushRestObl` (B(ii)): after `_tr_flush_block` (relaxed post),
`block_start = strstart`, `flush_pending` (relaxed post) and `strstart++; lookahead--`, the full invariant is
back (`dbS2_incEmit`), the arm is a `DeflateBlockStep` from the loop head (`dbS2_stepComp`), the loop re-entry
satisfies `DeflateSlowPre2` (`dbS2_slowPre_of`), and the `need_more` return the block post.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem dbS2_inc_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["strstart", "lookahead"] : List String)) ||
      decide (f.off + f.sz ≤ 172) || (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 180)) ||
      decide (184 ≤ f.off)) = true := by
  decide

theorem dbS2_inc_untouched {fld : String} (hnf : fld ∉ (["strstart", "lookahead"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((172 ≤ fd.off + j ∧ fd.off + j < 176) ∨ (180 ≤ fd.off + j ∧ fd.off + j < 184)) := by
  intro fd hmem hname j hj hp
  subst hname
  have := List.all_eq_true.mp dbS2_inc_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with ((h | h) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

end Zlib.Proof

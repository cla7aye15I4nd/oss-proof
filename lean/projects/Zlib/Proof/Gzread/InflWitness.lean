import Zlib.Proof.Core.Invariant

/-! # The `inflate` stream witness is determined by the memory (`Zlib.Proof.GzreadInflWitness`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof

theorem InflateStateInv.gzr_witness_unique {tags : TypeEnv} {gEnv : Env} {m : Mem} {s : Val} {iw iw' : InflateWitness}
    (h1 : InflateStateInv tags gEnv m s iw) (h2 : InflateStateInv tags gEnv m s iw') : iw = iw' := by
  obtain ⟨_, _, s1, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w1⟩, _⟩ := h1
  obtain ⟨_, _, s2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w2⟩, _⟩ := h2
  rw [s1] at s2
  have hst : iw.stBid = iw'.stBid := by injection s2 with s2; injection s2
  rcases iw with ⟨b, w⟩
  rcases iw' with ⟨b', w'⟩
  dsimp only at hst w1 w2
  subst hst
  cases w with
  | none =>
    cases w' with
    | none => rfl
    | some x => obtain ⟨e1, _⟩ := w1; obtain ⟨_, _, e2, _⟩ := w2; rw [e1] at e2; cases e2
  | some y =>
    cases w' with
    | none => obtain ⟨e1, _⟩ := w2; obtain ⟨_, _, e2, _⟩ := w1; rw [e1] at e2; cases e2
    | some x =>
      obtain ⟨_, _, e1, _⟩ := w1; obtain ⟨_, _, e2, _⟩ := w2; rw [e1] at e2
      injection e2 with e2; injection e2 with e2; subst e2; rfl

end Zlib.Proof

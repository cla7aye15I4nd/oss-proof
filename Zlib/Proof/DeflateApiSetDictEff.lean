import C99.Proof.LocalEffect

/-!
# Accumulating a local effect (`Zlib.Proof.DeflateApiSetDictEff`)

`dapiE_trans`: a local effect `m1 → m2` with fixed ranges `R` and whole-block footprint `O` (no allocation, no
free), followed by a step `m2 → m3` whose ranges lie in `R` or in `O` and whose whole-block footprint lies in `O`,
gives the same effect `m1 → m3` (the footprint blocks exist at `m1`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Proof C99.Proof.VCGen

theorem dapiE_trans {m1 m2 m3 : Mem} {os : OSState} {R R2 : List (BlockId × Nat × Nat)} {O M2 : BlockId → Prop}
    (h1 : LocalEffect m1 m2 os os R O (fun _ => False) (fun _ => False))
    (h2 : LocalEffect m2 m3 os os R2 M2 (fun _ => False) (fun _ => False))
    (hR : ∀ b i, InMutRanges R2 b i → ¬ O b → InMutRanges R b i)
    (hRt : ∀ b, TouchesBlock R2 b → ¬ O b → TouchesBlock R b)
    (hM : ∀ b, M2 b → O b)
    (hex : ∀ b, (TouchesBlock R b ∨ O b) → (m1.blocks b).isSome = true) :
    LocalEffect m1 m3 os os R O (fun _ => False) (fun _ => False) := by
  obtain ⟨hn1, _, hp1, hm1, _, hal1⟩ := h1
  obtain ⟨hn2, _, hp2, hm2, _, hal2⟩ := h2
  refine ⟨Nat.le_trans hn1 hn2, rfl, ?_, ?_, fun _ h => h.elim, ?_⟩
  · intro b hs hnt hno _
    have e1 := hp1 b hs hnt hno not_false
    have hs2 : (m2.blocks b).isSome = true := by rw [e1]; exact hs
    have hnt2 : ¬ TouchesBlock R2 b := fun ht => hnt (hRt b ht hno)
    rw [hp2 b hs2 hnt2 (fun hm => hno (hM b hm)) not_false, e1]
  · intro b blk hb hto _
    obtain ⟨blk2, hb2, hme2, hby2⟩ := hm1 b blk hb hto not_false
    by_cases h2 : TouchesBlock R2 b ∨ M2 b
    · obtain ⟨blk3, hb3, hme3, hby3⟩ := hm2 b blk2 hb2 h2 not_false
      refine ⟨blk3, hb3, hme2.trans hme3, fun hno i hi => ?_⟩
      have hnM : ¬ M2 b := fun hm => hno (hM b hm)
      rw [hby3 hnM i (fun hi2 => hi (hR b i hi2 hno)), hby2 hno i hi]
    · have hs2 : (m2.blocks b).isSome = true := by rw [hb2]; rfl
      have e2 := hp2 b hs2 (fun ht => h2 (Or.inl ht)) (fun hm => h2 (Or.inr hm)) not_false
      exact ⟨blk2, e2.trans hb2, hme2, hby2⟩
  · intro b blk hb1 hb3
    cases hb2 : m2.blocks b with
    | none =>
      obtain ⟨h1', h2', h3'⟩ := hal2 b blk hb2 hb3
      refine ⟨Nat.le_trans hn1 h1', h2', ?_⟩
      rcases h3' with h | ⟨h, _⟩
      · exact Or.inl h
      · exact h.elim
    | some blk2 =>
      obtain ⟨h1', h2', h3'⟩ := hal1 b blk2 hb1 hb2
      have hnO : ¬ O b := fun ho => by have := hex b (Or.inr ho); rw [hb1] at this; cases this
      have hnT : ¬ TouchesBlock R2 b := fun ht => by
        have := hex b (Or.inl (hRt b ht hnO)); rw [hb1] at this; cases this
      have e2 := hp2 b (by rw [hb2]; rfl) hnT (fun hm => hnO (hM b hm)) not_false
      rw [e2, hb2] at hb3
      cases hb3
      refine ⟨h1', Nat.lt_of_lt_of_le h2' hn2, ?_⟩
      rcases h3' with h | ⟨h, _⟩
      · exact Or.inl h
      · exact h.elim

end Zlib.Proof.DeflateApi

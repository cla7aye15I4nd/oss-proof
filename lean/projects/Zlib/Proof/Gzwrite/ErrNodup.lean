import Zlib.Proof.Gzwrite.ErrPre

/-! # Witness ownership after replacing `msg?` (`Zlib.Proof.GzwriteErrNodup`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_nodup_set_msg {gw : GzWitness} {mb? : Option BlockId}
    (hnd0 : ({ gw with msg? := none } : GzWitness).ownedList.Nodup)
    (hfr : ∀ mb, mb? = some mb → mb ∉ ({ gw with msg? := none } : GzWitness).ownedList) :
    ({ gw with msg? := mb? } : GzWitness).ownedList.Nodup := by
  cases mb? with
  | none => exact hnd0
  | some mb =>
    have hm := hfr mb rfl
    simp only [GzWitness.ownedList, Option.toList_some, Option.toList_none, List.nil_append, List.cons_append,
      List.mem_cons, not_or] at hnd0 hm ⊢
    obtain ⟨hm1, hm2, hm3⟩ := hm
    rcases List.nodup_cons.mp hnd0 with ⟨h1, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨h2, hnd2⟩
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hm3, hnd2⟩⟩⟩
    · simp only [List.mem_cons, not_or]; exact ⟨fun e => h1 (by rw [e]; exact .head _), fun e => hm1 e.symm,
        fun h => h1 (.tail _ h)⟩
    · simp only [List.mem_cons, not_or]; exact ⟨fun e => hm2 e.symm, h2⟩

theorem gzw_mem_set_msg {gw : GzWitness} {mb? : Option BlockId} {b : BlockId} :
    b ∈ ({ gw with msg? := mb? } : GzWitness).ownedList ↔
      b ∈ ({ gw with msg? := none } : GzWitness).ownedList ∨ mb? = some b := by
  cases mb? with
  | none => simp
  | some mb =>
    simp only [GzWitness.ownedList, Option.toList_some, Option.toList_none, List.nil_append, List.cons_append,
      List.mem_cons, Option.some.injEq]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr (Or.inr h))
    · rintro ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h.symm))

end Zlib.Proof

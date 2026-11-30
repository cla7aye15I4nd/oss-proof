import Zlib.Proof.Gzwrite.DirRefl
import Zlib.Proof.Gzwrite.InvTransferA

/-! # The direct-mode exit (`avail_in == 0`, `return 0`) establishes `GzCompPostC` (`Zlib.Proof.GzwriteDirExit`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_gzstate_field_again {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hne : fld ≠ "again") : fd.off + fd.sz ≤ 76 ∨ 80 ≤ fd.off := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  simp only [gzStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl (by decide) | exact Or.inr (by decide) | exact absurd hnm.symm hne

/-- The direct-loop frame as a local effect on `gz_state` (`again`, `strm.next_in` / `avail_in`) and `errno`. -/
theorem gzw_osLE_of_dirframe {m m' : Mem} {os : OSState} {gz e : BlockId}
    (hnb : m.nextBlock ≤ m'.nextBlock) (hfr : ∀ b, b ≠ gz → b ≠ e → m'.blocks b = m.blocks b)
    (hgzF : ∀ blk1, m.blocks gz = some blk1 → ∃ blk, m'.blocks gz = some blk ∧ BlockMetaEq blk1 blk ∧
      ∀ i, ¬ (76 ≤ i ∧ i < 80) → ¬ (136 ≤ i ∧ i < 152) → blk.bytes i = blk1.bytes i)
    (herrF : ∀ blk1, m.blocks e = some blk1 → ∃ blk, m'.blocks e = some blk ∧ BlockMetaEq blk1 blk ∧
      (BytesConcrete blk1 4 → BytesConcrete blk 4))
    (hgzS : (m.blocks gz).isSome = true) (herrS : (m.blocks e).isSome = true) (he : os.errnoBlk = e) :
    OSLocalEffect m m' os os [(gz, 76, 80), (gz, 136, 152)] (fun _ => False) (fun _ => False) (fun _ => False) := by
  subst he
  have hT : ∀ b, TouchesBlock [(gz, 76, 80), (gz, 136, 152)] b → b = gz := fun b ⟨r, hr, hrb⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact hrb.symm
  refine ⟨hnb, rfl, id, Or.inl rfl, fun b _ hnt _ _ hne _ => hfr b (fun h => hnt ⟨_, .head _, h.symm⟩) hne,
    fun b blk hb _ htm _ _ => ?_, fun eblk heb _ _ => let ⟨b, h1, h2, h3⟩ := herrF eblk heb; ⟨b, h1, h2, fun hc _ _ => h3 hc⟩, fun _ h => h.elim, fun b blk hb hn => ?_,
    fun b blk hn hs => ?_⟩
  · rcases htm with ht | h
    · have := hT b ht; subst this
      obtain ⟨blk', hb', hme, hby⟩ := hgzF blk hb
      refine ⟨blk', hb', hme, fun _ i hi => hby i (fun h => hi ⟨_, .head _, rfl, h.1, h.2⟩)
        (fun h => hi ⟨_, .tail _ (.head _), rfl, h.1, h.2⟩)⟩
    · exact h.elim
  · exfalso
    by_cases h1 : b = gz
    · subst h1; obtain ⟨_, hb', _⟩ := hgzF blk hb; rw [hn] at hb'; cases hb'
    by_cases h2 : b = os.errnoBlk
    · subst h2; obtain ⟨_, hb', _⟩ := herrF blk hb; rw [hn] at hb'; cases hb'
    · rw [hfr b h1 h2, hb] at hn; cases hn
  · exfalso
    by_cases h1 : b = gz
    · subst h1; rw [hn] at hgzS; cases hgzS
    by_cases h2 : b = os.errnoBlk
    · subst h2; rw [hn] at herrS; cases herrS
    · rw [hfr b h1 h2, hn] at hs; cases hs

end Zlib.Proof

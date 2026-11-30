import Zlib.Proof.Gzwrite.Init.Err2

/-! # The memory effect of a failed `deflateInit2_` as an `OSLocalEffect` (`Zlib.Proof.GzwriteInitDeflEff`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_osLE_deflInit2_fail {m m' : Mem} {os : OSState} {gz : BlockId}
    {mr : List (BlockId × Nat × Nat)} {mb al : BlockId → Prop}
    (hLE : LocalEffect m m' os os mr mb al (fun _ => False))
    (htouch : ∀ b, (TouchesBlock mr b ∨ mb b) → b = gz)
    (hpor : PreservesOutsideRange m m' gz 136 112)
    (hnhl : NoHeapLeak m m' (fun _ => False)) :
    OSLocalEffect m m' os os [(gz, 136, 248)] (fun _ => False) (fun _ => False) (fun _ => False) := by
  rcases hLE.to_osLocalEffect with ⟨hn, he, hb, hstr, hp, hm, hew, hfr, hdr, hal⟩
  have h136 : ((136 : Int64)).toInt = 136 := by decide
  refine ⟨hn, he, hb, hstr, fun b hs hnt _ _ hne hse => ?_, fun b blk hbk hne htm _ hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1', h2', h3'⟩ := hew eblk heb hnf hse
      ⟨e', h1', h2', fun hc ht _ => h3' hc
        (fun t => ht (by have := htouch _ (Or.inl t); rw [this]; exact ⟨_, .head _, rfl⟩))
        (fun x => ht (by have := htouch _ (Or.inr x); rw [this]; exact ⟨_, .head _, rfl⟩))⟩,
    fun b hf => hf.elim, hdr, fun b blk h0 h1 => ?_⟩
  · refine hp b hs (fun ht => hnt ?_) (fun hmb => hnt ?_) (fun h => h) hne hse
    · have := htouch b (Or.inl ht); subst this; exact ⟨_, .head _, rfl⟩
    · have := htouch b (Or.inr hmb); subst this; exact ⟨_, .head _, rfl⟩
  · rcases htm with ⟨r, hr, hrb⟩ | hf
    · simp only [List.mem_singleton] at hr; subst hr
      simp only at hrb; subst hrb
      obtain ⟨blk', hb', hs', ha', hp', hk', hba'⟩ := hpor.1 blk hbk
      obtain ⟨blk'', hb'', hby⟩ := hpor.2 blk hbk
      rw [hb'] at hb''; cases hb''
      refine ⟨blk', hb', ⟨hs', ha', hp', hk', hba'⟩, fun _ i hi => hby i ?_⟩
      rw [h136]
      by_cases h1 : i < 136
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        refine Classical.byContradiction fun h2 => hi ⟨_, .head _, rfl, by show 136 ≤ i; omega, by show i < 248; omega⟩
    · exact hf.elim
  · obtain ⟨n1, n2, hk⟩ := hal b blk h0 h1
    refine ⟨n1, n2, ?_⟩
    rcases hk with hk | ⟨_, hh, _⟩
    · exact Or.inl hk
    · rcases hnhl b blk h1 hh with h | h
      · rw [h0] at h; cases h
      · exact h.elim

end Zlib.Proof

import Zlib.Proof.Gzwrite.Init.DeflEff

/-! # Successful `deflateInit2_`: its effect as an `OSLocalEffect`, witness uniqueness (`Zlib.Proof.GzwriteInitDeflOkEff`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_osLE_deflInit2_ok {m m' : Mem} {os : OSState} {gz : BlockId}
    {mr : List (BlockId × Nat × Nat)} {mb al : BlockId → Prop}
    (hLE : LocalEffect m m' os os mr mb al (fun _ => False))
    (htouch : ∀ b, (TouchesBlock mr b ∨ mb b) → b = gz)
    (hpor : PreservesOutsideRange m m' gz 136 112) :
    OSLocalEffect m m' os os [(gz, 136, 248)] (fun _ => False) al (fun _ => False) := by
  rcases hLE.to_osLocalEffect with ⟨hn, he, hb, hstr, hp, hm, hew, hfr, hdr, hal⟩
  have h136 : ((136 : Int64)).toInt = 136 := by decide
  refine ⟨hn, he, hb, hstr, fun b hs hnt _ _ hne hse => ?_, fun b blk hbk hne htm _ hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1', h2', h3'⟩ := hew eblk heb hnf hse
      ⟨e', h1', h2', fun hc ht _ => h3' hc
        (fun t => ht (by have := htouch _ (Or.inl t); rw [this]; exact ⟨_, .head _, rfl⟩))
        (fun x => ht (by have := htouch _ (Or.inr x); rw [this]; exact ⟨_, .head _, rfl⟩))⟩,
    fun b hf => hf.elim, hdr, hal⟩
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

theorem gzw_dw_unique {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp1 sp2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInvCore tags gEnv m sp1 dw1) (h2 : DeflateStateInvCore tags gEnv m sp2 dw2)
    (hst : dw1.stBid = dw2.stBid) : dw1 = dw2 := by
  obtain ⟨s1, w1, p1, hd1, b1⟩ := dw1
  obtain ⟨s2, w2, p2, hd2, b2⟩ := dw2
  simp only at hst
  subst hst
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wa, _, pa, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wb, _, pb, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩, _⟩
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qa, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qb, _⟩
  have e1 := wa.symm.trans wb
  have e2 := pa.symm.trans pb
  have e3 := ha.symm.trans hb
  have e4 := qa.symm.trans qb
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

end Zlib.Proof

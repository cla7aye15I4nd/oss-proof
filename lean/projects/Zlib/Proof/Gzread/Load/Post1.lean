import Zlib.Proof.Gzread.Load.VC18

/-! # `gz_load` exit posts: helpers (`Zlib.Proof.GzreadLoadPost1`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem block_eq_of_meta_bytes {blk blk' : Block} (hm : BlockMetaEq blk blk') (hb : ∀ i, blk'.bytes i = blk.bytes i) :
    blk' = blk := by
  cases blk; cases blk'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  congr 1
  funext i; exact hb i

/-- Dropping an empty range from an `OSLocalEffect` footprint. -/
theorem OSLocalEffect.drop_empty {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {a f : BlockId → Prop} {b : BlockId} {lo : Nat}
    (heff : OSLocalEffect m m' os os' (mr ++ [(b, lo, lo)]) (fun _ => False) a f)
    (hbe : b ≠ os.errnoBlk) :
    OSLocalEffect m m' os os' mr (fun _ => False) a f := by
  obtain ⟨hn, he, hbud, hstr, hpres, hmut, herrw, hfr, hdr, hal⟩ := heff
  have hin : ∀ x i, InMutRanges (mr ++ [(b, lo, lo)]) x i → InMutRanges mr x i := fun x i ⟨r, hr, h1, h2, h3⟩ => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨r, hr, h1, h2, h3⟩
    · simp only [List.mem_singleton] at hr; subst hr; dsimp only at h2 h3; omega
  refine ⟨hn, he, hbud, hstr, fun x hx hnt hnm hnf hne hse => ?_, fun x blk hx hne htm hnf hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1, h2, h3⟩ := herrw eblk heb hnf hse
      ⟨e', h1, h2, fun hc ht hm => h3 hc (fun ⟨r, hr, hrb⟩ => by
        rcases List.mem_append.mp hr with hr | hr
        · exact ht ⟨r, hr, hrb⟩
        · simp only [List.mem_singleton] at hr; subst hr; exact hbe hrb) hm⟩, hfr, hdr, hal⟩
  · by_cases ht : TouchesBlock (mr ++ [(b, lo, lo)]) x
    · obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut x blk hblk hne (Or.inl ht) hnf hse
      rw [hb', hblk, block_eq_of_meta_bytes hmeta (fun i => hbytes hnm i (fun hi => ?_))]
      obtain ⟨r, hr, h1, _⟩ := hin x i hi
      exact hnt ⟨r, hr, h1⟩
    · exact hpres x hx ht hnm hnf hne hse
  · have ht : TouchesBlock (mr ++ [(b, lo, lo)]) x := by
      rcases htm with ⟨r, hr, h1⟩ | hf
      · exact ⟨r, List.mem_append_left _ hr, h1⟩
      · exact hf.elim
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut x blk hx hne (Or.inl ht) hnf hse
    exact ⟨blk', hb', hmeta, fun hnm i hi => hbytes hnm i (fun h => hi (hin x i h))⟩

/-- `gz_state` fields disjoint from the `gz_load` store ranges (`again`, `eof`, `x.have`) survive. -/
theorem gz_field_pres {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gz : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) (hnf : ¬ f gz)
    (hse : os.strerrorBlk ≠ some gz)
    (hranges : ∀ r ∈ mr, r.1 = gz → r.2 = (76, 80) ∨ r.2 = (88, 92) ∨ r.2 = (0, 4))
    {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (hd : (80 ≤ fd.off ∨ fd.off + fd.sz ≤ 76) ∧ (92 ≤ fd.off ∨ fd.off + fd.sz ≤ 88) ∧ 4 ≤ fd.off) :
    readField? prog.tags m' (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld :=
  readField?_gz_of_osLocalEffect h heff hb hne hnf (fun hs => absurd hs hse) hf (fun r hr hr1 => by
    rcases hranges r hr hr1 with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega)

theorem strm_field_pres {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {gz : BlockId} {blk : Block} {a f : BlockId → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (heff : OSLocalEffect m m' os os' mr (fun _ => False) a f)
    (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk) (hnf : ¬ f gz)
    (hse : os.strerrorBlk ≠ some gz)
    (hranges : ∀ r ∈ mr, r.1 = gz → r.2 = (76, 80) ∨ r.2 = (88, 92) ∨ r.2 = (0, 4))
    {fld : String} {fd : FieldDesc} (hf : zStreamSchema.field? fld = some fd) :
    readField? prog.tags m' (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld :=
  readField?_strm_of_osLocalEffect h heff hb hne hnf (fun hs => absurd hs hse) hf (fun r hr hr1 => by
    rcases hranges r hr hr1 with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega)

end Zlib.Proof

import Zlib.Proof.Inflate.Main.Env

/-!
# `Zlib.Proof.InflateMainCtxHead` — `IfCtx` field group: the header blocks (`hheadBlks`)

`ifc_headBlks`: the block facts of the caller's `gz_header` blocks (cell and the `extra` / `name` /
`comment` buffers) from the contract's `IfHeadContract` (`InflateHeaderReady`, `HeaderDisjoint`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem ifc_wr_blk {m : Mem} {p : Val} {n : Nat} {b : BlockId} (hw : Writable m p n)
    (hp : PtrBlock p = some b) : ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw := by
  obtain ⟨b', o, blk, hpe, hb, hperm, _⟩ := hw
  subst hpe; simp only [PtrBlock, Option.some.injEq] at hp; subst hp
  exact ⟨blk, hb, hperm⟩

theorem ifc_headBlks {tags : TypeEnv} {iw : InflateWitness} {sb : BlockId} {soff : Int64}
    {nextIn nextOut : Val} {availIn availOut : Nat} {m : Mem} {head : Val}
    (hc : IfHeadContract tags iw (.ptr sb soff) nextIn nextOut availIn availOut m head) :
    ∀ b, IfHeadBlk tags m head b →
      (∃ blk, m.blocks b = some blk ∧ blk.perm = .rw) ∧ b ≠ sb ∧ b ∉ iw.ownedList ∧
      (0 < availOut → PtrBlock nextOut ≠ some b) ∧ (0 < availIn → PtrBlock nextIn ≠ some b) := by
  intro b hb
  rcases hc with rfl | ⟨⟨htc, hdo, _, ep, emax, np, nmax, cp, cmax, hep, _, hnp, _, hcp, _,
    hew, hnw, hcw, _, _, _, _, _, _⟩, hds, hdi, hdout, _⟩
  · rcases hb with h | ⟨f, _, p, hrd, _⟩
    · simp [PtrBlock] at h
    · simp [readField?] at hrd
  obtain ⟨hd0, hde, hdn, hdc⟩ := hds
  -- generic disjointness from `HeaderDisjoint` for the block `b`
  have hdisj : ∀ q, HeaderDisjoint tags m head q → PtrBlock q ≠ some b := by
    intro q hq
    obtain ⟨q0, qe, qn, qc⟩ := hq
    rcases hb with h | ⟨f, hf, p, hrd, hpb⟩
    · exact q0 b h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact qe p hrd b hpb
      · exact qn p hrd b hpb
      · exact qc p hrd b hpb
  have hsb : PtrBlock (Val.ptr sb soff) ≠ some b := hdisj _ ⟨hd0, hde, hdn, hdc⟩
  refine ⟨?_, fun h => hsb (by rw [h]; rfl), ?_,
    fun hpos => hdisj _ (hdout.resolve_left (by omega)),
    fun hpos => hdisj _ (hdi.resolve_left (by omega))⟩
  · rcases hb with h | ⟨f, hf, p, hrd, hpb⟩
    · obtain ⟨b', o, blk, hpe, hbk, hperm, _⟩ := htc
      subst hpe; simp only [PtrBlock, Option.some.injEq] at h; subst h
      exact ⟨blk, hbk, hperm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [hep] at hrd; cases hrd
        rcases hew with rfl | ⟨hw, _⟩
        · simp [PtrBlock] at hpb
        · exact ifc_wr_blk hw hpb
      · rw [hnp] at hrd; cases hrd
        rcases hnw with rfl | ⟨hw, _⟩
        · simp [PtrBlock] at hpb
        · exact ifc_wr_blk hw hpb
      · rw [hcp] at hrd; cases hrd
        rcases hcw with rfl | ⟨hw, _⟩
        · simp [PtrBlock] at hpb
        · exact ifc_wr_blk hw hpb
  · rcases hb with h | ⟨f, hf, p, hrd, hpb⟩
    · exact hdo b h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [hep] at hrd; cases hrd
        rcases hew with rfl | ⟨_, hd⟩
        · simp [PtrBlock] at hpb
        · exact hd b hpb
      · rw [hnp] at hrd; cases hrd
        rcases hnw with rfl | ⟨_, hd⟩
        · simp [PtrBlock] at hpb
        · exact hd b hpb
      · rw [hcp] at hrd; cases hrd
        rcases hcw with rfl | ⟨_, hd⟩
        · simp [PtrBlock] at hpb
        · exact hd b hpb

end Zlib.Proof.InflateMain

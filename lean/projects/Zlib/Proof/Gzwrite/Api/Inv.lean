import Zlib.Proof.Gzwrite.Api.Congr

/-! # `GzwaInvStep`: `ZlibInv` across a coherent write step (`Zlib.Proof.GzwriteApiInv`)

A coherent write step (`FrozenGzWriteStepPost m os gw m' os' gw'`) of a handle `gw` of `ZlibInv` touches only
`gw`'s and `gw'`'s blocks, allocates only `gw'`-blocks absent from `m`, frees only `gw`-blocks, and may replace the
`strerror` buffer.  Every other stream / handle is untouched; read-only globals other than the old `strerror` buffer
are unchanged (`gzwa_inflate_congr_x` / `gzwa_gz_congr_x` handle the old buffer); `GzStrmMsgSafe` of the other handles
survives a new `strerror` buffer because `strm.msg` of a read handle points to a block live in `m`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzwa_preservesBlockMeta {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (heff : OSLocalEffect m m' os os' mr mb a f)
    {b : BlockId} (hnf : ¬ f b)
    (hse : os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) :
    PreservesBlockMeta m m' b := by
  intro blk hb
  by_cases hne : b = os.errnoBlk
  · subst hne
    obtain ⟨eblk', he', hmeta, _⟩ := heff.2.2.2.2.2.2.1 blk hb hnf hse
    exact ⟨eblk', he', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
  · by_cases htm : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hb hne htm hnf hse
      exact ⟨blk', hb', hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    · have hnot := not_or.mp htm
      have heq := OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) hnot.1 hnot.2 hnf hne hse
      exact ⟨blk, heq.trans hb, rfl, rfl, rfl, rfl, rfl⟩


/-- `StreamStateInv` of an untouched stream across an `OSLocalEffect`, read-only globals preserved except `x`. -/
theorem gzwa_stream_untouched_x {tags : TypeEnv} {gEnv : Env}
    {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop} {x : BlockId}
    (heff : OSLocalEffect m m' os os' mr mb alloced freed)
    {p : BlockId × StreamWit} (hp : StreamStateInv tags gEnv m p.1 p.2.kind p.2)
    (hp_not_own : ¬ (p.1 ∈ p.2.ownedList))
    (hsb : ¬ TouchesBlock mr p.1 ∧ ¬ mb p.1 ∧ ¬ freed p.1 ∧ p.1 ≠ os.errnoBlk ∧
      (os.strerrorBlk = some p.1 → os'.strerrorBlk = os.strerrorBlk))
    (hown : ∀ b ∈ p.2.ownedList, ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ freed b ∧ b ≠ os.errnoBlk ∧
      (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk))
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ x →
      m'.blocks b = m.blocks b)
    (hxl : ∀ b, gEnv.lookup "lenfix" = some (b, codeConstTy.array (some 512)) → b ≠ x)
    (hxd : ∀ b, gEnv.lookup "distfix" = some (b, codeConstTy.array (some 32)) → b ≠ x)
    (hwin_ib : ∀ ibw, p.2 = .inflateBack ibw →
      ¬ freed ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk)) :
    StreamStateInv tags gEnv m' p.1 p.2.kind p.2 := by
  have hst_some : (m.blocks p.1).isSome = true := by
    have hne : p.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ p.2.stBid_mem_ownedList)
    have hst_f : readField? tags m (.ptr p.1 0) "z_stream_s" "state" = some (.ptr p.2.stBid 0) :=
      hp.state_eq
    cases hsb_b : m.blocks p.1 with
    | some _ => rfl
    | none =>
      exfalso
      unfold readField? Sem.readVal at hst_f
      dsimp only [bind, Option.bind] at hst_f
      cases hlay : fieldLayout? tags (.structTy "z_stream_s") "state" with
      | none => simp [hlay] at hst_f
      | some fl =>
        simp only [hlay] at hst_f
        cases hu : fl.2.unqual <;> simp [hu, hsb_b, Mem.readBytes, CTy.intKind?, CTy.unqual] at hst_f
        exact absurd hst_f.1 hne
  have hsb_eq : m'.blocks p.1 = m.blocks p.1 :=
    OSLocalEffect.blocks_eq_of_isSome heff hst_some hsb.1 hsb.2.1 hsb.2.2.1 hsb.2.2.2.1 hsb.2.2.2.2
  have hpres_own : ∀ b ∈ p.2.ownedList, m'.blocks b = m.blocks b := by
    intro b hb
    obtain ⟨blk, hbm, _, _⟩ := hp.owned_heap b hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hown b hb
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  have hsa :
      readField? tags m' (.ptr p.1 0) "z_stream_s" "state" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "state" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "zalloc" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "zalloc" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "zfree" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "zfree" ∧
      readField? tags m' (.ptr p.1 0) "z_stream_s" "opaque" =
        readField? tags m (.ptr p.1 0) "z_stream_s" "opaque" :=
    ⟨readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq,
     readField?_congr_block tags hsb_eq, readField?_congr_block tags hsb_eq⟩
  rcases p with ⟨sb, sw⟩
  cases sw with
  | deflate dw =>
    refine ⟨DeflateStateInv.congr_blocks hpres_own
      ⟨hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2, readField?_congr_block tags hsb_eq⟩ hp.1, ?_⟩
    obtain ⟨dt, hdt⟩ := hp.2.1
    exact ⟨⟨dt, by rw [readIntField?_congr_block tags hsb_eq]; exact hdt⟩,
      hp.2.2.congr_block (hpres_own dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList]))⟩
  | inflate iw =>
    exact gzwa_inflate_congr_x rfl hpres_own hsa hroG hxl hxd hp
  | inflateBack ibw =>
    dsimp only [StreamStateInv, StreamWit.kind] at hp ⊢
    obtain ⟨hnf_w, hse_w⟩ := hwin_ib ibw rfl
    have hwin_m : Writable m (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      hp.2.2.2.2.2.1
    have hwin' : Writable m' (.ptr ibw.winBid ibw.winOff) (2 ^ ibw.wbits) :=
      (gzwa_preservesBlockMeta heff hnf_w hse_w).writable hwin_m
    exact InflateBackInv.congr_blocks
      (hpres_own ibw.stBid (by simp [StreamWit.ownedList, InflateBackWitness.ownedList]))
      hwin' hsa hp

/-- Replacing one sublist of a duplicate-free concatenation by a duplicate-free list whose new elements avoid the
rest. -/
theorem gzwa_nodup_replace {α : Type} {S L1 G G' L2 : List α}
    (hnd : (S ++ (L1 ++ (G ++ L2))).Nodup) (hG' : G'.Nodup)
    (hnew : ∀ x ∈ G', x ∉ G → x ∉ S ∧ x ∉ L1 ∧ x ∉ L2) :
    (S ++ (L1 ++ (G' ++ L2))).Nodup := by
  rw [List.nodup_append] at hnd ⊢
  obtain ⟨hS, h1, hd1⟩ := hnd
  rw [List.nodup_append] at h1 ⊢
  obtain ⟨hL1, h2, hd2⟩ := h1
  rw [List.nodup_append] at h2 ⊢
  obtain ⟨hG, hL2, hd3⟩ := h2
  have hmem : ∀ x ∈ G', x ∈ G ∨ (x ∉ S ∧ x ∉ L1 ∧ x ∉ L2) := fun x hx => by
    by_cases hg : x ∈ G
    · exact Or.inl hg
    · exact Or.inr (hnew x hx hg)
  refine ⟨hS, ⟨hL1, ⟨hG', hL2, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
  · rcases hmem a ha with hg | ⟨_, _, hn⟩
    · exact hd3 a hg b hb
    · exact fun h => hn (h ▸ hb)
  · rcases List.mem_append.mp hb with hb | hb
    · rcases hmem b hb with hg | ⟨_, hn, _⟩
      · exact hd2 a ha b (List.mem_append_left _ hg)
      · exact fun h => hn (h ▸ ha)
    · exact hd2 a ha b (List.mem_append_right _ hb)
  · rcases List.mem_append.mp hb with hb | hb
    · exact hd1 a ha b (List.mem_append_left _ hb)
    · rcases List.mem_append.mp hb with hb | hb
      · rcases hmem b hb with hg | ⟨hn, _, _⟩
        · exact hd1 a ha b (List.mem_append_right _ (List.mem_append_left _ hg))
        · exact fun h => hn (h ▸ ha)
      · exact hd1 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))

end Zlib.Proof.GzwriteApi

import Zlib.Proof.Gzwrite.Zero.Steps

/-! # `gz_zero`: stores into `strm` / `x.pos` / `skip` keep `GzwZB` (`Zlib.Proof.GzwriteZeroSteps2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

private theorem gzw_mem_list4 {fld : String} (hm : fld ∈ (["want", "direct", "level", "strategy"] : List String)) :
    fld = "want" ∨ fld = "direct" ∨ fld = "level" ∨ fld = "strategy" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; exact hm

/-- A store into `strm` at offsets `[lo, hi) ⊆ [136, 152)` (`next_in` / `avail_in`). -/
theorem gzw_zb_strm_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {m m1 : Mem} {os : OSState} {lo hi : Nat}
    (B : GzwZB prog gEnv m0 os0 gz mm osm sz ib m os) (hmut : MemMutRange m m1 gz lo hi)
    (hlo : 136 ≤ lo) (hhi : hi ≤ 152) :
    GzwZB prog gEnv m0 os0 gz mm osm sz ib m1 os ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m1 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) ∧
    readField? prog.tags m1 (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ lo ∨ hi ≤ 136 + fd.off) →
      readField? prog.tags m1 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld) ∧
    (∀ b, b ≠ gz → m1.blocks b = m.blocks b) := by
  obtain ⟨⟨hsz, h8, hszM, hin, hfl⟩, W⟩ := B
  obtain ⟨gw, hg, _, hpre⟩ := gzw_wit_pre W
  subst hg
  obtain ⟨hlib, hinv, hmode, hfresh, _, _⟩ := hpre
  obtain ⟨gzb, hgzb, _⟩ := hinv.2.1
  have hne : gw.gzBid ≠ os.errnoBlk := fun e =>
    (hfresh _ (by simp [GzWitness.ownedList])).2 (e.trans hlib.2.2.errnoBlkEq)
  have E : OSLocalEffect m m1 os os [(gw.gzBid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m os _).step_range_mem hmut (by rw [hgzb]; rfl) (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have hG' : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => readField?_gz_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; omega))
  have hZ : ∀ fld fd, zStreamSchema.field? fld = some fd → (136 + fd.off + fd.sz ≤ lo ∨ hi ≤ 136 + fd.off) →
      readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf hd => readField?_strm_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  obtain ⟨hX1, hX2⟩ := gzw_readField_x_of_eff h E hgzb hne
  have hd16 : ∀ r ∈ [(gw.gzBid, lo, hi)], r.1 = gw.gzBid → 16 ≤ r.2.1 := fun r hr _ => by
    simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega
  have hd24 : ∀ r ∈ [(gw.gzBid, lo, hi)], r.1 = gw.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
    simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega
  have hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [hG' "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode
  have W1 := gzw_wit_step_gz W E (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl) hmut.2.1 (fun blk hb => let ⟨b1, h1, h2, _⟩ := hmut.2.2 blk hb; ⟨b1, h1, h2⟩)
    hsz (by omega) hin (fun fld fd hf _ hle _ => hG' fld fd hf hle) (hX1 hd16)
    (fun s p hs hp h0 => ⟨s, p, by unfold readIntField? at hs ⊢; rw [hG' "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs,
      by unfold readIntField? at hp ⊢; rw [hX2 hd24]; exact hp, rfl, h0, Int.le_refl _⟩)
    (fun fld fd hf h16 => hZ fld fd hf (Or.inr (by omega))) hmode1
  refine ⟨⟨⟨?_, h8, hszM, by rw [hG' "in" _ (by gz_schema_field_tac) (by decide)]; exact hin, fun fld hm => ?_⟩, W1⟩,
    hG', hX2 hd24, hZ, hmut.2.1⟩
  · unfold readNatField? at hsz ⊢; rw [hG' "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz
  · rw [← hfl fld hm]
    rcases gzw_mem_list4 hm with rfl | rfl | rfl | rfl <;> exact hG' _ _ (by gz_schema_field_tac) (by decide)

/-- `state->x.pos += n; state->skip -= n;` with `n ≤ skip`. -/
theorem gzw_zb_posskip_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {mm : Mem} {osm : OSState} {sz : Nat} {ib : BlockId} {m m1 m2 : Mem} {os : OSState}
    {s p : Int} {n : Nat}
    (B : GzwZB prog gEnv m0 os0 gz mm osm sz ib m os)
    (hmut1 : MemMutRange m m1 gz 16 24) (hmut2 : MemMutRange m1 m2 gz 112 120)
    (hs : readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some s)
    (hp : readIntField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" = some p)
    (hs2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "skip" = some (s - n))
    (hp2 : readIntField? prog.tags m2 (.ptr gz 0) "gzFile_s" "pos" = some (p + n)) (hn : (n : Int) ≤ s) :
    GzwZB prog gEnv m0 os0 gz mm osm sz ib m2 os ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "skip" → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m2 (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld) ∧
    (∀ b, b ≠ gz → m2.blocks b = m.blocks b) := by
  obtain ⟨⟨hsz, h8, hszM, hin, hfl⟩, W⟩ := B
  obtain ⟨gw, hg, _, hpre⟩ := gzw_wit_pre W
  subst hg
  obtain ⟨hlib, hinv, hmode, hfresh, _, _⟩ := hpre
  obtain ⟨gzb, hgzb, _⟩ := hinv.2.1
  have hne : gw.gzBid ≠ os.errnoBlk := fun e =>
    (hfresh _ (by simp [GzWitness.ownedList])).2 (e.trans hlib.2.2.errnoBlkEq)
  obtain ⟨gzb1, hgzb1, _, _⟩ := hmut1.2.2 gzb hgzb
  have E : OSLocalEffect m m2 os os [(gw.gzBid, 16, 24), (gw.gzBid, 112, 120)] (fun _ => False) (fun _ => False)
      (fun _ => False) :=
    ((OSLocalEffect.refl_mr m os _).step_range_mem hmut1 (by rw [hgzb]; rfl) (.head _) (Nat.le_refl _)
      (Nat.le_refl _)).step_range_mem hmut2 (by rw [hgzb1]; rfl) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
  have hG' : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "skip" → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hns h24 _ => by
      have hsk := gzw_gzstate_field_skip hf hns
      exact readField?_gz_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (dsimp only; omega))
  have hZ : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E hgzb hne id (fun _ => rfl) hf (fun r hr _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (dsimp only; omega))
  obtain ⟨hX1, _⟩ := gzw_readField_x_of_eff h E hgzb hne
  have hd16 : ∀ r ∈ [(gw.gzBid, 16, 24), (gw.gzBid, 112, 120)], r.1 = gw.gzBid → 16 ≤ r.2.1 := fun r hr _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (dsimp only; omega)
  have hmode1 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [hG' "mode" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hmode
  have hoth2 : ∀ b, b ≠ gw.gzBid → m2.blocks b = m.blocks b := fun b hb => (hmut2.2.1 b hb).trans (hmut1.2.1 b hb)
  have W1 := gzw_wit_step_gz W E (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl) hoth2
    (fun blk hb => by
      obtain ⟨b1, h1, e1, _⟩ := hmut1.2.2 blk hb
      obtain ⟨b2, h2, e2, _⟩ := hmut2.2.2 b1 h1
      exact ⟨b2, h2, ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.1.trans e1.2.2.1, e2.2.2.2.1.trans e1.2.2.2.1,
        e2.2.2.2.2.trans e1.2.2.2.2⟩⟩)
    hsz (by omega) hin
    (fun fld fd hf h24 hle hns => hG' fld fd hf hns h24 hle) (hX1 hd16)
    (fun s' p' hs' hp' _ => by
      rw [hs] at hs'; cases hs'; rw [hp] at hp'; cases hp'
      exact ⟨_, _, hs2, hp2, by omega, by omega, by omega⟩)
    (fun fld fd hf _ => hZ fld fd hf) hmode1
  refine ⟨⟨⟨?_, h8, hszM, by rw [hG' "in" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hin,
    fun fld hm => ?_⟩, W1⟩, hG', hZ, hoth2⟩
  · unfold readNatField? at hsz ⊢; rw [hG' "size" _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)]; exact hsz
  · rw [← hfl fld hm]
    rcases gzw_mem_list4 hm with rfl | rfl | rfl | rfl <;>
      exact hG' _ _ (by gz_schema_field_tac) (by decide) (by decide) (by decide)

end Zlib.Proof

import Zlib.Proof.Gzread.Fetch.Post
import Zlib.Proof.Gzread.Look.Spec

/-! # `gz_fetch` frame obligations and packaging against the coherent post
(`Zlib.Proof.GzreadFetchSpec`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_fetchPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzFetchPre prog gEnv m0 os0 m_clean os args) :
    GzFetchPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, hargs, hstep, hhave⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  exact ⟨gw, hargs, hslot.gzReadStepPreCore hstep, by rw [readNatField?_congr_block prog.tags hag]; exact hhave⟩

theorem gzr_fetchPostCoh_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzFetchPostCoh prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzFetchPostCoh prog gEnv m0 os0 m os args rv m2 os' := by
  intro gwX hX hsX
  obtain ⟨r, gw', hrv, ⟨hr, hpos, hskip, hinvT, hhave, hbud1, hbud2, hstep, hsz⟩, F⟩ := hpo gwX hX hsX
  have hg := hblks gw'.gzBid
  refine ⟨r, gw', hrv, ⟨hr, by rw [readIntField?_congr_block prog.tags hg]; exact hpos,
    by rw [readIntField?_congr_block prog.tags hg]; exact hskip,
    fun x hx hlt => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (hinvT x hx hlt),
    fun h0 h1 h2 => ?_, hbud1, hbud2, hstep.post_ext hle hblks,
    by rw [readNatField?_congr_block prog.tags hg]; exact hsz⟩, F.post_ext hle hblks⟩
  rw [readNatField?_congr_block prog.tags hg] at h2
  rcases hhave h0 h1 h2 with ⟨⟨e, he, hne⟩, hav⟩ | hB
  · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hg]; exact he, hne⟩,
      by rw [readNatField?_congr_block prog.tags hg]; exact hav⟩
  · exact Or.inr hB

theorem gzr_fetchPostCoh_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzFetchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzFetchPostCoh prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gw0, hargs0, hstep0, _⟩ := hp
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, hstep, _⟩, _⟩ := hpo gw0 hargs0 (hslot.gzReadStepPreCore hstep0)
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzr_fetchPostCoh_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (_hp : GzFetchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzFetchPostCoh prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzFetchPostCoh prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  intro gw hargs hst
  have hlib0 := hst.1
  obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
  have hgz_n : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨r, gw', hrv, ⟨hr, hpos, hskip, hinvT, hhave, hbud1, hbud2, hstep, hsz⟩, F⟩ :=
    hpo gw hargs (hslot.gzReadStepPreCore hst)
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid']; exact hgz_n
  have hDg := hD _ hgz'
  have hAg := hA _ hgz_n
  refine ⟨r, gw', hrv, ⟨hr,
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, hskip, readIntField?_congr_block prog.tags hAg],
    fun x hx hlt => hslot.drop_gzStateInvBase hstk (hinvT x (by rwa [readIntField?_congr_block prog.tags hAg]) hlt),
    fun h0 h1 h2 => ?_, hbud1, hbud2, hstep.drop hslot hstk hlib0,
    by rw [readNatField?_congr_block prog.tags hDg, ← readNatField?_congr_block prog.tags hAg]; exact hsz⟩,
    F.drop hslot hstk hlib0⟩
  rw [readNatField?_congr_block prog.tags hDg] at h2
  rcases hhave (by rwa [readNatField?_congr_block prog.tags hAg]) h1 h2 with ⟨⟨e, he, hne⟩, hav⟩ | hB
  · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
      by rw [readNatField?_congr_block prog.tags hDg]; exact hav⟩
  · exact Or.inr hB

private theorem gzr_fetch_params_scalar : ∀ q ∈ gzreadTU_fn_gz_fetch.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_fetch, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- `gz_fetch` against the coherent post, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzrFetchSpecCohOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_fetch
      (annotateCStmt cfgS gzreadTU_fn_gz_fetch.body) (annotateCStmt cfgT gzreadTU_fn_gz_fetch.body)
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_fetch
    (annotateCStmt cfgS gzreadTU_fn_gz_fetch.body) (annotateCStmt cfgT gzreadTU_fn_gz_fetch.body) _ _
    h.prog_fns_gz_fetch (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzr_fetch_params_scalar (Or.inl rfl)
    gzr_fetchPostCoh_ext gzr_fetchPre_mono gzr_fetchPostCoh_stack
    (fun hslot hp hpo => gzr_fetchPostCoh_drop hslot (gzr_fetchPostCoh_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof.Gzread

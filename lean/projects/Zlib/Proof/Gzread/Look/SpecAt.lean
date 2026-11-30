import Zlib.Proof.Gzread.Look.Spec
import Zlib.Proof.Gzread.PostsCoh

/-! # `gz_look` against the pre-tied post `GzrLookAt`: frame obligations and packaging
(`Zlib.Proof.GzreadLookSpecAt`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_lookTail7_congr {prog : Prog} {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness} {r : BitVec 32}
    (h1 : m2.blocks gw'.gzBid = m1.blocks gw'.gzBid)
    (hst : ∀ iw', gw'.stream? = some (.inl iw') → m2.blocks iw'.stBid = m1.blocks iw'.stBid)
    (hsz : r.toInt = 0 →
      ∃ sz how',
        readNatField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8 ∧
        readIntField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "how" = some how' ∧
        (how' = 0 ∨ how' = 1 ∨ how' = 2) ∧
        (how' = 2 →
          ∃ iw', gw'.stream? = some (.inl iw') ∧
            readNatField? prog.tags m1 (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m1 (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
            ∀ rb, os.readBudget = some rb →
              ∃ rb', os'.readBudget = some rb' ∧
                (rb' < rb ∨
                  (rb' = rb ∧
                    ∀ availIn0 availIn',
                      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                      readNatField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                      availIn' ≤ availIn0))) ∧
        (how' = 1 → readNatField? prog.tags m1 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0)) :
    r.toInt = 0 →
      ∃ sz how',
        readNatField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8 ∧
        readIntField? prog.tags m2 (.ptr gw'.gzBid 0) "gz_state" "how" = some how' ∧
        (how' = 0 ∨ how' = 1 ∨ how' = 2) ∧
        (how' = 2 →
          ∃ iw', gw'.stream? = some (.inl iw') ∧
            readNatField? prog.tags m2 (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m2 (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
            ∀ rb, os.readBudget = some rb →
              ∃ rb', os'.readBudget = some rb' ∧
                (rb' < rb ∨
                  (rb' = rb ∧
                    ∀ availIn0 availIn',
                      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                      readNatField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                      availIn' ≤ availIn0))) ∧
        (how' = 1 → readNatField? prog.tags m2 (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) := by
  intro h0
  obtain ⟨sz, hw, x1, x2, x3, x4, x5, x6⟩ := hsz h0
  obtain ⟨s2, h2, y1, y2, y3, y4, y5⟩ := gzLookPostTail_congr (gw := gw) (os := os) (os' := os') h1 hst
    (fun _ => ⟨sz, hw, x1, x2, x3, x4, x5⟩) h0
  refine ⟨s2, h2, y1, y2, y3, y4, y5, fun e => ?_⟩
  have hh : readIntField? prog.tags m1 (.ptr gw'.gzBid 0) "gz_state" "how" = some h2 := by
    rw [← readIntField?_congr_block prog.tags h1]; exact y3
  rw [x3] at hh; cases hh
  rw [readNatField?_congr_block prog.tags h1]; exact x6 e

theorem gzr_lookAt_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzrLookAt prog gEnv m0 os0 m os args rv m1 os') : GzrLookAt prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨gw, r, gw', hargs, hrv, hst, hr, hinvI, hpos, hskip, hh1, hh0, hbud1, hbud2, hfz, hsz, hfl, hsc⟩ := hpo
  have hg := hblks gw'.gzBid
  refine ⟨gw, r, gw', hargs, hrv, hst, hr,
    fun hi => GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) (hinvI hi),
    by rw [readIntField?_congr_block prog.tags hg]; exact hpos, by rw [readIntField?_congr_block prog.tags hg]; exact hskip,
    fun h0 h1 => by rw [readNatField?_congr_block prog.tags hg]; exact hh1 h0 h1, fun h0 h1 hhow => ?_, hbud1, hbud2,
    hfz.post_ext hle hblks, gzr_lookTail7_congr hg (fun iw' _ => hblks iw'.stBid) hsz, gzr_lookFail_congr hg hfl,
    by rw [readNatField?_congr_block prog.tags hg]; exact hsc⟩
  rw [readIntField?_congr_block prog.tags hg] at hhow
  obtain ⟨hA, hB⟩ := hh0 h0 h1 hhow
  refine ⟨by rw [readNatField?_congr_block prog.tags hg]; exact hA, ?_⟩
  rcases hB with ⟨⟨e, he, hne⟩, hav⟩ | hB
  · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hg]; exact he, hne⟩,
      by rw [readNatField?_congr_block prog.tags hg]; exact hav⟩
  · exact Or.inr hB

theorem gzr_lookAt_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzLookPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzrLookAt prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfz, _⟩ := hpo
  have hspp := hfz.1.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem gzr_lookAt_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzLookPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzrLookAt prog gEnv m0 os0 m os args rv m_after os') :
    GzrLookAt prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, hargs0, hstep0, _⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨gw, r, gw', hargs, hrv, hst, hr, hinvI, hpos, hskip, hh1, hh0, hbud1, hbud2, hfz, hsz, hfl, hsc⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    have ha := hargs
    rw [hargs0] at ha; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
  have hgw : gw = gw0 := by
    have hm := hslot.gzReadStepPreCore hstep0
    exact (GzStateInvBase.gzr_witness_unique hm.2.1 hst.2.1 hgeq.symm hm.2.2.1).symm
  subst hgw
  have hbid' : gw'.gzBid = gw.gzBid := hfz.1.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid']; exact hgz_n
  have hDg := hD _ hgz'
  have hAg := hA _ hgz_n
  have hinv' := hfz.1.2.2.2.2.1
  have hst' : ∀ iw', gw'.stream? = some (.inl iw') → (dropBlks m_after bs).blocks iw'.stBid = m_after.blocks iw'.stBid :=
    fun iw' hiw => by
      obtain ⟨blk, hblk, hk, _⟩ := hinv'.owned_heap iw'.stBid (by
        simp [GzWitness.ownedList, GzWitness.streamOwnedList, hiw, InflateWitness.ownedList])
      exact hD _ (hslot.drop_blocks_eq_of_nonStack hstk hblk (by rw [hk]; decide)).1
  refine ⟨gw, r, gw', hargs, hrv, hstep0, hr,
    fun hi => hslot.drop_gzStateInvBase hstk (hinvI (hslot.gzStateInvBase hi)),
    by rw [readIntField?_congr_block prog.tags hDg, hpos, readIntField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, hskip, readIntField?_congr_block prog.tags hAg],
    fun h0 h1 => by rw [readNatField?_congr_block prog.tags hDg]; exact hh1 (by rwa [readNatField?_congr_block prog.tags hAg]) h1,
    fun h0 h1 hhow => ?_, hbud1, hbud2, hfz.drop hslot hstk hlib0, ?_, gzr_lookFail_congr hDg hfl,
    by rw [readNatField?_congr_block prog.tags hDg, ← readNatField?_congr_block prog.tags hAg]; exact hsc⟩
  · rw [readIntField?_congr_block prog.tags hDg] at hhow
    obtain ⟨hA', hB⟩ := hh0 (by rwa [readNatField?_congr_block prog.tags hAg]) h1 hhow
    refine ⟨by rw [readNatField?_congr_block prog.tags hDg]; exact hA', ?_⟩
    rcases hB with ⟨⟨e, he, hne⟩, hav⟩ | hB
    · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
        by rw [readNatField?_congr_block prog.tags hDg]; exact hav⟩
    · exact Or.inr hB
  · intro h0
    obtain ⟨sz, how', hs, hs8, hh, hh3, h2, h7⟩ := gzr_lookTail7_congr hDg hst' hsz h0
    refine ⟨sz, how', hs, hs8, hh, hh3, fun hw2 => ?_, h7⟩
    obtain ⟨iw', hiw, hmd, hbt, hrb⟩ := h2 hw2
    refine ⟨iw', hiw, hmd, hbt, fun rb hr' => ?_⟩
    obtain ⟨rb', hr'', hc⟩ := hrb rb hr'
    refine ⟨rb', hr'', ?_⟩
    rcases hc with hc | ⟨he, hav⟩
    · exact Or.inl hc
    · exact Or.inr ⟨he, fun a0 a' ha0 ha' => hav a0 a' (by rwa [← readNatField?_congr_block prog.tags hAg] at ha0) ha'⟩

private theorem gzr_look_params_scalar : ∀ q ∈ gzreadTU_fn_gz_look.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_look, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

noncomputable def gzrLookSpecOfVCAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_look
      (annotateCStmt cfgS gzreadTU_fn_gz_look.body) (annotateCStmt cfgT gzreadTU_fn_gz_look.body)
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_look
    (annotateCStmt cfgS gzreadTU_fn_gz_look.body) (annotateCStmt cfgT gzreadTU_fn_gz_look.body) _ _
    h.prog_fns_gz_look (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzr_look_params_scalar (Or.inl rfl)
    gzr_lookAt_ext gzLookPre_mono gzr_lookAt_stack
    (fun hslot hp hpo => gzr_lookAt_drop hslot (gzr_lookAt_stack hslot hp hpo).2.1 hp hpo) hvc

/-- The frozen-typed `gz_look` spec from the pre-tied one. -/
noncomputable def gzrLookSpecFrozenOfAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  S.weakenPost (fun _ _ _ _ _ _ h => gzr_lookFrozen_of_at h) (fun hslot hp hpo => frozenGzLookPost_stack hslot hp hpo)
    (fun hslot hp hpo => frozenGzLookPost_drop hslot (frozenGzLookPost_stack hslot hp hpo).2.1 hp hpo)

/-- The coherent-typed `gz_look` spec from the pre-tied one. -/
theorem gzr_lookSpecCoh_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (h : GzrLookAt prog gEnv m0 os0 m os args rv m' os') : FrozenGzLookPostCoh prog gEnv m0 os0 m os args rv m' os' :=
  gzr_lookCoh_of_at h

end Zlib.Proof.Gzread

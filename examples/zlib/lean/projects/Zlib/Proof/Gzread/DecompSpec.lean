import Zlib.Proof.Gzread.PostsCoh
import Zlib.Proof.Gzread.Look.Spec

/-! # `gz_decomp` frame obligations and packaging against the coherent post
(`Zlib.Proof.GzreadDecompSpec`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_writable_congr {m1 m2 : Mem} {p : Val} {n : Nat}
    (heq : ∀ b, PtrBlock p = some b → m2.blocks b = m1.blocks b) (h : Writable m1 p n) : Writable m2 p n := by
  obtain ⟨b, off, blk, hp, hb, rest⟩ := h
  subst hp
  exact ⟨b, off, blk, rfl, (heq b (by simp [PtrBlock])).trans hb, rest⟩

theorem gzr_decompPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzDecompPre prog gEnv m0 os0 m_clean os args) :
    GzDecompPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, sz, ao, no, hargs, hstep, hs, hs8, hhow, hno, hao, hpos, hwr, hdj, hhv, hpb⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  refine ⟨gw, sz, ao, no, hargs, hslot.gzReadStepPreCore hstep, by rw [readNatField?_congr_block prog.tags hag]; exact hs,
    hs8, by rw [readIntField?_congr_block prog.tags hag]; exact hhow, by rw [readField?_congr_block prog.tags hag]; exact hno,
    by rw [readNatField?_congr_block prog.tags hag]; exact hao, hpos, gzr_writable_congr (fun b hb => ?_) hwr, hdj,
    by rw [readNatField?_congr_block prog.tags hag]; exact hhv,
    fun x hx => hpb x (by rwa [readIntField?_congr_block prog.tags hag] at hx)⟩
  obtain ⟨b', off, blk, hp', hb', _⟩ := hwr
  subst hp'; simp [PtrBlock] at hb; subst hb
  exact hslot.agree _ (hslot.not_mem_of_some hb')

theorem gzr_decompW_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness} {r : BitVec 32}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hw : GzrDecompPostW prog gEnv m0 os0 m os gw r gw' m1 os') : GzrDecompPostW prog gEnv m0 os0 m os gw r gw' m2 os' := by
  obtain ⟨no, ao, xh, ao', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ := hw
  have hg := hblks gw'.gzBid
  refine ⟨no, ao, xh, ao', c1, c2, c3, by rw [readNatField?_congr_block prog.tags hg]; exact c4,
    by rw [readNatField?_congr_block prog.tags hg]; exact c5, c6, c7, by rw [readField?_congr_block prog.tags hg]; exact c8,
    ?_, fun ob ooff he => PreservesOutsideRange.congr_blocks_right hblks (c10 ob ooff he),
    by rw [readIntField?_congr_block prog.tags hg]; exact c11, by rw [readIntField?_congr_block prog.tags hg]; exact c12,
    c13, c14, by rw [readNatField?_congr_block prog.tags hg]; exact c15, fun h0 h1 => ?_, c17, c18, c19.post_ext hle hblks⟩
  · rcases c9 with h | h
    · exact Or.inl h
    · right
      obtain ⟨b, off, blk, hp, hb, rest⟩ := h
      exact ⟨b, off, blk, hp, (hblks b).trans hb, rest⟩
  · rcases c16 h0 h1 with ⟨⟨e, he, hne⟩, hav⟩ | ⟨hhow, hrb⟩
    · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hg]; exact he, hne⟩,
        by rw [readNatField?_congr_block prog.tags hg]; exact hav⟩
    · refine Or.inr ⟨by rw [readIntField?_congr_block prog.tags hg]; exact hhow, fun rb h => ?_⟩
      obtain ⟨rb', h1', h2'⟩ := hrb rb h
      refine ⟨rb', h1', h2'.imp id (fun ⟨e1, e2⟩ => ⟨e1, fun a0 a' ha0 ha' => e2 a0 a' ha0 ?_⟩)⟩
      rwa [readNatField?_congr_block prog.tags hg] at ha'

theorem gzr_decompPostCoh_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzDecompPostCoh prog gEnv m0 os0 m os args rv m2 os' := by
  intro gw hX hsX
  obtain ⟨r, gw', no, hrv, hw, hno, F⟩ := hpo gw hX hsX
  exact ⟨r, gw', no, hrv, gzr_decompW_ext hle hblks hw, hno, F.post_ext hle hblks⟩

/-- From the precondition at `m_clean`: the coherent post's `next_out` block is not a new stack slot. -/
theorem gzr_decomp_nextOut_notin {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {bs : List BlockId} {gw : GzWitness} {no : Val} {nb : BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzDecompPre prog gEnv m0 os0 m_clean os [.ptr gw.gzBid 0])
    (hno : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some no) (hnb : PtrBlock no = some nb) :
    nb ∉ bs := by
  obtain ⟨gw0, _, _, no0, hargs, hstep, _, _, _, hno0, _, _, hwr, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw0.gzBid (hslot.not_mem_of_some hgb)
  rw [← hargs] at hno0 hag
  rw [← readField?_congr_block prog.tags hag, hno] at hno0
  cases hno0
  obtain ⟨b', off, blk, hp', hb', _⟩ := hwr
  subst hp'; simp [PtrBlock] at hnb; subst hnb
  exact hslot.not_mem_of_some hb'

theorem gzr_decompPostCoh_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzDecompPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  have hp0 := hp
  obtain ⟨gw0, _, _, _, hargs0, hstep0, _⟩ := hp
  subst hargs0
  obtain ⟨_, _, no, _, _, hno, F⟩ := hpo gw0 rfl (hslot.gzReadStepPreCore hstep0)
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hspp.1, fun x hx blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => ?_), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩
  exact gzr_decomp_nextOut_notin hslot hp0 hno h hx

theorem gzr_decompPostCoh_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzDecompPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzDecompPostCoh prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  intro gw hargs hst
  have hp0 := hp
  rw [hargs] at hp0
  have hlib0 := hst.1
  obtain ⟨gblk, hgb, _⟩ := hst.2.1.2.1
  have hgz_n : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨r, gw', no, hrv, ⟨no', ao, xh, ao', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
    c17, c18, c19⟩, hno, F⟩ := hpo gw hargs (hslot.gzReadStepPreCore hst)
  have hbid' : gw'.gzBid = gw.gzBid := c19.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid']; exact hgz_n
  have hDg := hD _ hgz'
  have hAg := hA _ hgz_n
  rw [hno] at c2; cases c2
  have hnin : ∀ nb, PtrBlock no = some nb → nb ∉ bs := fun nb hnb => gzr_decomp_nextOut_notin hslot hp0 hno hnb
  refine ⟨r, gw', no, hrv, ⟨no, ao, xh, ao', c1, by rw [readField?_congr_block prog.tags hAg] at hno; exact hno,
    by rw [← readNatField?_congr_block prog.tags hAg]; exact c3, by rw [readNatField?_congr_block prog.tags hDg]; exact c4,
    by rw [readNatField?_congr_block prog.tags hDg]; exact c5, c6, c7, by rw [readField?_congr_block prog.tags hDg]; exact c8,
    ?_, fun ob ooff he => hslot.drop_preservesOutsideRange (hnin ob (by rw [he]; rfl)) (c10 ob ooff he),
    by rw [readIntField?_congr_block prog.tags hDg, c11, readIntField?_congr_block prog.tags hAg],
    by rw [readIntField?_congr_block prog.tags hDg, c12, readIntField?_congr_block prog.tags hAg],
    c13, c14, by rw [readNatField?_congr_block prog.tags hDg, c15, readNatField?_congr_block prog.tags hAg],
    fun h0 h1 => ?_, c17, c18, c19.drop hslot hstk hlib0⟩,
    by rw [← readField?_congr_block prog.tags hAg]; exact hno, F.drop hslot hstk hlib0⟩
  · rcases c9 with h | h
    · exact Or.inl h
    · right
      obtain ⟨b, off, blk, hp', hb, rest⟩ := h
      have hbn := hnin b (by rw [hp']; rfl)
      exact ⟨b, off, blk, hp', (hD b hbn).trans hb, rest⟩
  · rcases c16 h0 h1 with ⟨⟨e, he, hne⟩, hav⟩ | ⟨hhow, hrb⟩
    · exact Or.inl ⟨⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
        by rw [readNatField?_congr_block prog.tags hDg]; exact hav⟩
    · refine Or.inr ⟨by rw [readIntField?_congr_block prog.tags hDg]; exact hhow, fun rb h => ?_⟩
      obtain ⟨rb', h1', h2'⟩ := hrb rb h
      refine ⟨rb', h1', h2'.imp id (fun ⟨e1, e2⟩ => ⟨e1, fun a0 a' ha0 ha' => ?_⟩)⟩
      refine e2 a0 a' (by rwa [readNatField?_congr_block prog.tags hAg]) (by rwa [readNatField?_congr_block prog.tags hDg] at ha')
        |>.imp id (fun hc hiw => hc ?_)
      obtain ⟨iw, h1, h2, h3⟩ := hiw
      obtain ⟨sblk, hsb, _⟩ := hst.2.1.owned_heap iw.stBid (by
        simp [GzWitness.ownedList, GzWitness.streamOwnedList, h1, InflateWitness.ownedList])
      have hs := hA _ (hslot.not_mem_of_some hsb)
      exact ⟨iw, h1, by rw [readNatField?_congr_block prog.tags hs]; exact h2,
        by rw [readNatField?_congr_block prog.tags hs]; exact h3⟩

private theorem gzr_decomp_params_scalar : ∀ q ∈ gzreadTU_fn_gz_decomp.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_decomp, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

noncomputable def gzrDecompSpecCohOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_decomp
      (annotateCStmt cfgS gzreadTU_fn_gz_decomp.body) (annotateCStmt cfgT gzreadTU_fn_gz_decomp.body)
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs gzreadTU_fn_gz_decomp
    (annotateCStmt cfgS gzreadTU_fn_gz_decomp.body) (annotateCStmt cfgT gzreadTU_fn_gz_decomp.body) _ _
    h.prog_fns_gz_decomp (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gzr_decomp_params_scalar (Or.inl rfl)
    gzr_decompPostCoh_ext gzr_decompPre_mono gzr_decompPostCoh_stack
    (fun hslot hp hpo => gzr_decompPostCoh_drop hslot (gzr_decompPostCoh_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof.Gzread

import Zlib.Proof.Gzread.Api.Direct5

/-! # Public read functions as callees: `FrozenCallSafeSpec` from a body VC against `GzraPre` / `GzraPost`
(`Zlib.Proof.GzreadApiCall`) -/

namespace Zlib.Proof.GzreadApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzra_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzraPre prog gEnv m0 os0 m_clean os args) :
    GzraPre prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, file, rest, hargs, hcase⟩ := hp
  refine ⟨hslot.libGlobalsOk hlib, file, rest, hargs, ?_⟩
  rcases hcase with h0 | ⟨gw, hf, hinv, hfr, hsv, hsafe⟩
  · exact Or.inl h0
  · obtain ⟨gblk, hgb, _⟩ := hinv.2.1
    exact Or.inr ⟨gw, hf, hslot.mono_gzStateInv hinv, hfr, hslot.osStrerrorValid hsv,
      hsafe.congr_block (hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)) rfl⟩

/-- From the precondition at `m_clean` and a post at `m`: the stack-frame facts. -/
theorem gzra_post_stack {retOk : Val → Prop} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzraPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzraPost retOk prog gEnv m0 os0 m os args rv m' os') :
    StackPostPreserved m m' (fun _ => False) := by
  obtain ⟨hlib, file, rest, rfl, hcase⟩ := hp
  obtain ⟨_, _, _, hc⟩ := hpo
  rcases hc with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
  · exact OSLocalEffect.to_stackPostPreserved_lib (hslot.libGlobalsOk hlib) heff hstr
      (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩)
  · rcases hcase with rfl | ⟨gw, rfl, hinv, hfr, hsv, hsafe⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
      subst hhd
      have hpre' := gzra_pre_mono hslot ⟨hlib, _, rest, rfl, Or.inr ⟨gw, rfl, hinv, hfr, hsv, hsafe⟩⟩
      obtain ⟨hlib', _, _, he, hcase'⟩ := hpre'
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hcase' with hc | ⟨gw', hf', hinv', hfr', hsv', hsafe'⟩
      · cases hc
      · simp only [Val.ptr.injEq, and_true] at hf'
        have e := GzStateInvBase.gzr_witness_unique hinv' (hslot.mono_gzStateInv hinv) hf'.symm (by rw [← hf']; exact hmode)
        subst e
        obtain ⟨_, F, _⟩ := hstep gw' hf'.symm hinv'
          ⟨hlib', GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hinv', by rw [← hf']; exact hmode,
            hfr', hsv', hsafe'⟩
        exact F.1.2.2.2.2.2.2.2.2.2.2.2.1

theorem gzra_post_drop {retOk : Val → Prop} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzraPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzraPost retOk prog gEnv m0 os0 m os args rv m_after os') :
    GzraPost retOk prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨hr, hb1, hb2, hc⟩ := hpo
  refine ⟨hr, hb1, hb2, ?_⟩
  rcases hc with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
  · exact Or.inl ⟨heff.post_drop hslot (fun _ _ h => h), hstr⟩
  · obtain ⟨hlib, file, rest, rfl, hcase⟩ := hp
    rcases hcase with rfl | ⟨gw, rfl, hinv, hfr, hsv, hsafe⟩
    · simp at hhd
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
    subst hhd
    obtain ⟨gblk, hgb, _⟩ := hinv.2.1
    have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
    refine Or.inr ⟨gw.gzBid, rfl, by rw [← readIntField?_congr_block prog.tags hag]; exact hmode,
      fun gwX hgX hiX hsX => ?_⟩
    obtain ⟨gw', F, hT⟩ := hstep gwX hgX (hslot.mono_gzStateInv hiX) (hslot.gzReadStepPreCore hsX)
    exact ⟨gw', F.drop hslot hstk hsX.1, hslot.drop_gzStateInvBase hstk hT⟩

/-- A public read function with a body VC against `GzraPre` / `GzraPost`, as a callee. -/
noncomputable def gzraSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {retOk : Val → Prop} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn (annotateCStmt {} fn.body) (annotateCStmt {} fn.body)
      (GzraPre prog gEnv m0 os0) (GzraPost retOk prog gEnv m0 os0))
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) fn (GzraPre prog gEnv m0 os0)
      (GzraPost retOk prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs fn (annotateCStmt {} fn.body) (annotateCStmt {} fn.body) _ _
    hfn (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) hsc (Or.inl hret)
    (fun hle hblks hpo => gzra_post_ext hle hblks hpo) gzra_pre_mono
    (fun hslot hp hpo => let hs := gzra_post_stack hslot hp hpo
      ⟨hs.1, fun x _ blk hbm hk => (hs.2 x blk hbm hk).1 id, fun x blk hbm hk => (hs.2 x blk hbm hk).2⟩)
    (fun hslot hp hpo => gzra_post_drop hslot
      (fun x _ blk hbm hk => ((gzra_post_stack hslot hp hpo).2 x blk hbm hk).1 id) hp hpo) hvc

/-- The handle of a `GzraPre` argument list is live. -/
theorem gzra_pre_live {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : GzraPre prog gEnv m0 os0 m os args) :
    ∀ gb, args[0]? = some (.ptr gb 0) → (m.blocks gb).isSome = true := by
  intro gb hg
  obtain ⟨_, file, rest, rfl, hcase⟩ := hp
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
  subst hg
  rcases hcase with h0 | ⟨gw, hf, hinv, _⟩
  · cases h0
  · simp only [Val.ptr.injEq, and_true] at hf
    subst hf
    obtain ⟨gblk, hgb, _⟩ := hinv.2.1
    rw [hgb]; rfl

theorem gzra_restImp_drop {tags : TypeEnv} {m_clean m m_after : Mem} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hlive : ∀ gb, args[0]? = some (.ptr gb 0) → (m_clean.blocks gb).isSome = true)
    (h : GzraRestImp 0 tags m args m_after) : GzraRestImp 0 tags m_clean args (dropBlks m_after bs) := by
  intro gb hg hr
  have hn : gb ∉ bs := hslot.not_mem_of_isSome (hlive gb hg)
  exact (h gb hg (hr.congr_block (hslot.agree gb hn))).congr_block (dropBlks_blocks_not_mem _ _ hn)

/-- A public read function with a body VC against `GzraPre` / `GzraPostR` (any annotation), as a callee. -/
noncomputable def gzraSpecOfVCR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {retOk : Val → Prop} (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (fn : FnDef) (cfg : AnnConfig)
    (hfn : prog.fns fn.name = some fn) (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret : fn.retTy.isVoid = false)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn (annotateCStmt cfg fn.body) (annotateCStmt cfg fn.body)
      (GzraPreR prog gEnv m0 os0) (GzraPostR retOk prog gEnv m0 os0))
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) fn (GzraPreR prog gEnv m0 os0)
      (GzraPostR retOk prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local specs fn (annotateCStmt cfg fn.body) (annotateCStmt cfg fn.body) _ _
    hfn (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) hsc (Or.inl hret)
    (fun hle hblks hpo => ⟨gzra_post_ext hle hblks hpo.1, hpo.2.congr_post hblks⟩)
    (fun hslot hp => ⟨gzra_pre_mono hslot hp.1, fun gb hg =>
      (hp.2 gb hg).congr_block (hslot.agree gb (hslot.not_mem_of_isSome (gzra_pre_live hp.1 gb hg)))⟩)
    (fun hslot hp hpo => let hs := gzra_post_stack hslot hp.1 hpo.1
      ⟨hs.1, fun x _ blk hbm hk => (hs.2 x blk hbm hk).1 id, fun x blk hbm hk => (hs.2 x blk hbm hk).2⟩)
    (fun hslot hp hpo => ⟨gzra_post_drop hslot
      (fun x _ blk hbm hk => ((gzra_post_stack hslot hp.1 hpo.1).2 x blk hbm hk).1 id) hp.1 hpo.1,
      gzra_restImp_drop hslot (gzra_pre_live hp.1) hpo.2⟩) hvc

end Zlib.Proof.GzreadApi

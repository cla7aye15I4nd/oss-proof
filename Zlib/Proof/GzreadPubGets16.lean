import Zlib.Proof.GzreadPubGets15

/-! # `gzgets` loop body: one iteration (`GzrpGetsIterHyp`) from statements 1–5 and the named rest
`GzrpGSegCHyp` (`Zlib.Proof.GzreadPubGets16`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_GBL_cons (LA : LoopAnn) : ∃ hd tl, gzrpGBody LA = .block (hd :: tl) ∧ gzrpGBL LA = hd :: tl := by
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg]
  simp only [List.drop]
  exact ⟨_, _, rfl, rfl⟩

theorem gzrp_gets_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 c : CallContract} {c3 : CallContract}
    (hc2 : contracts "gz_fetch" = some c2) (hsym2 : c2.sym = "gz_fetch") (hret2 : c2.retTy = .int .i32)
    (hpt2 : c2.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty)) (hva2 : c2.variadic = false)
    (HC2 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzFetchPre prog gEnv m0 os0 mS osS args →
      c2.pre mS osS args ∧ ∀ rv m'' os'', c2.post mS osS args rv m'' os'' →
        Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 mS osS args rv m'' os'')
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HCR : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mS osS args →
      c.pre mS osS args ∧ ∀ rv m2 os2, c.post mS osS args rv m2 os2 → GzRoomPostS prog mS osS args rv m2 os2)
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HC : GzrpGSegCHyp prog gEnv m0 os0 strict contracts (gzrpGLA prog gEnv m0 os0 strict)) :
    GzrpGetsIterHyp prog gEnv m0 os0 strict contracts := by
  intro m os gw b o bv K m1 os1 gw1 s j eolV nV hgw hmode St hbf hbud _ hA hjL HN HBr
  obtain ⟨gw2, G⟩ := gzrp_GI_of_at hgw St hbf hA hjL
  rcases s with ⟨r, stk, mm, oss⟩
  have hr := hA.2.1
  have hstk := G.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only at hr hstk
  subst hr hstk
  have hbudS : strict = true → oss.readBudget.isSome = true := fun hs => G.2.2.2.2.2.2.2.2.1 (hbud hs)
  have HB := gzrp_gets_segB (LA := gzrpGLA prog gEnv m0 os0 strict) h hc hsym hret hpt hva HCR hc3 hsym3 hret3
    hpt3 hva3 HC3 HC
  obtain ⟨hd, tl, e1, e2⟩ := gzrp_GBL_cons (gzrpGLA prog gEnv m0 os0 strict)
  rw [e1, vcStmtGen_block_cons_mk, ← e2]
  refine gzrp_gets_segA h hc2 hsym2 hret2 hpt2 hva2 HC2 HB _ gw.gzBid b o bv j eolV nV mm oss gw2 _ G hbudS
    ⟨fun s' j' e' n' hjj he hA' => ?_, fun s' j' e' n' hA' => ?_⟩
  · rcases s' with ⟨r', stk', mm', oss'⟩
    have hr' := hA'.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstk'⟩ := hA'.2.2.2.2.2
    dsimp only at hr' hstk' ⊢
    subst hr' hstk'
    erw [gzrd_exitBlockR rfl rfl]
    exact (HN _ j' e' n' hjj he hA').1
  · rcases s' with ⟨r', stk', mm', oss'⟩
    have hr' := hA'.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hstk'⟩ := hA'.2.2.2.2.2
    dsimp only at hr' hstk' ⊢
    subst hr' hstk'
    erw [gzrd_exitBlockR rfl rfl]
    exact HBr _ j' e' n' hA'

/-- **`H_gzgets`** from the inflate bundle and the named rest of the loop body (statement 6 on:
`memchr`, the `eol` test, `memcpy` and the accounting), both modes. -/
theorem gzrp_gzgets_safeC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (HCS : GzrpGSegCHyp prog gEnv m0 os0 false (gzrpGetsSpecs h userExt hi).toContracts
      (gzrpGLA prog gEnv m0 os0 false))
    (HCT : GzrpGSegCHyp prog gEnv m0 os0 true (gzrpGetsSpecs h userExt hi).toTermSpecs.toContracts
      (gzrpGLA prog gEnv m0 os0 true)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract := by
  have FF := gzrp_safeFacts (gzrpFetchF h userExt hi)
  have FR := gzrp_safeFacts (gzrdRoomSpecS h userExt).toSafeSpec
  have FE := gzrp_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  exact gzrp_gzgets_safeI h hi
    (gzrp_gets_iter h rfl (gzrpFetchF h userExt hi).sym_eq (gzrpFetchF h userExt hi).retTy_eq
      (gzrpFetchF h userExt hi).paramTys_eq (gzrpFetchF h userExt hi).variadic_eq (fun m1 os1 args _ hp => FF m1 os1 args hp)
      rfl (gzrdRoomSpecS h userExt).sym_eq (gzrdRoomSpecS h userExt).retTy_eq (gzrdRoomSpecS h userExt).paramTys_eq
      (gzrdRoomSpecS h userExt).variadic_eq (fun m1 os1 args _ hp => FR m1 os1 args hp)
      rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq (fun m1 os1 args _ hp => FE m1 os1 args hp) HCS)
    (gzrp_gets_iter h rfl (gzrpFetchF h userExt hi).sym_eq (gzrpFetchF h userExt hi).retTy_eq
      (gzrpFetchF h userExt hi).paramTys_eq (gzrpFetchF h userExt hi).variadic_eq (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FF m1 os1 args hp).1⟩, (FF m1 os1 args hp).2⟩)
      rfl (gzrdRoomSpecS h userExt).sym_eq (gzrdRoomSpecS h userExt).retTy_eq (gzrdRoomSpecS h userExt).paramTys_eq
      (gzrdRoomSpecS h userExt).variadic_eq (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FR m1 os1 args hp).1⟩, (FR m1 os1 args hp).2⟩)
      rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩) HCT)

end Zlib.Proof.GzreadPub

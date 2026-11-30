import Zlib.Proof.Gzwrite.Init.Err
import Zlib.Proof.Gzwrite.Init.Fail
import Zlib.Proof.Gzwrite.Init.Wire2

/-! # `gz_init`: the `out`-allocation failure branch (`Zlib.Proof.GzwriteInitOutFail`)

Proves `GzInitOutFailHyp`: `{ free(state->in); gz_error(state, Z_MEM_ERROR, "out of memory"); return -1; }`
after `state->out = NULL`, VC and post (via `gzInitErrRet`; the `in` block is allocated and freed again). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem osLE_drop_mb {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (h : OSLocalEffect m m' os os' mr mb a f) (hmb : ∀ b, mb b → (m.blocks b).isNone = true) :
    OSLocalEffect m m' os os' mr (fun _ => False) a f := by
  rcases h with ⟨h1, h2, h3, h4, hp, hm, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, fun b hs hnt _ hnf hne hse => hp b hs hnt (fun hb => by
      have := hmb b hb; cases hmm : m.blocks b <;> simp_all) hnf hne hse, fun b blk hb hne htm hnf hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1', h2', h3'⟩ := h7 eblk heb hnf hse
      ⟨e', h1', h2', fun hc ht _ => h3' hc ht (fun x => by have := hmb _ x; rw [heb] at this; cases this)⟩, h8, h9, h10⟩
  rcases htm with ht | hf
  · obtain ⟨blk', h1', h2', h3'⟩ := hm b blk hb hne (Or.inl ht) hnf hse
    exact ⟨blk', h1', h2', fun _ => h3' (fun hmbb => by have := hmb b hmbb; rw [hb] at this; cases this)⟩
  · exact hf.elim

/-- `gz_error(state, Z_MEM_ERROR, "out of memory"); return -1;` (the tail of the `out` failure block). -/
def gzInitOutFailTail : List AnnStmt :=
  match gzInitOutFail with
  | .block (_ :: l) => l
  | _ => []

theorem gzw_errRet_list {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler}
    {D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)}
    {kk : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : ∀ (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
      GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
      ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m2 os2 →
        kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) :
    vcStmtListGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) kk
      { regs := gzInitRegs gz, stack := [], mem := m, os := os } gzInitOutFailTail := by
  have hctr : (gzInitSpecs h userExt D).toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := rfl
  dsimp only [gzInitOutFailTail, gzInitOutFail, gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_init]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzInitRegs]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨by decide, fun sb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_error_mem h userExt gz sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := H sb hle base
  refine ⟨Hpre, fun rv m2 os2 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact Hpost rv m2 os2 hpo

theorem gzInitOutFail_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)) :
    GzInitOutFailHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D) := by
  intro m os gz m'' os' hok n m3 os3 m4 hpo3 hw4 k2 hk2
  obtain ⟨gw0, n0, bid, m', hgz0, hp, hpo0, _, hw0⟩ := hok
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  -- `in = malloc(...)` succeeded
  obtain ⟨hos, hle, hres⟩ := hpo0
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨_, bid', blk, _, hrv, _, hge, hlt2, hnone, hsome, _, _, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  -- `out = malloc(...)` failed
  obtain ⟨hos3, hle3, hres3⟩ := hpo3
  subst os3
  have hall3 : ∀ b, m3.blocks b = m''.blocks b := by
    rcases hres3 with ⟨_, hall⟩ | ⟨_, _, _, _, hrv, _⟩
    · exact hall
    · cases hrv
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgz_ne : gw.gzBid ≠ bid := fun e => by rw [e, hnone] at hgzb; cases hgzb
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hgz' : m'.blocks gw.gzBid = some gzBlk := (hoth _ hgz_ne).trans hgzb
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, hgz', hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hoth _ hgz_ne)]; exact hpath)
  obtain ⟨m5, hw5, hsat5, hmutA⟩ := hsat'.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm5 : m5 = m'' := Option.some.inj (hw5.symm.trans hw0)
  subst m5
  obtain ⟨gzB5, hgz5, hmeta5, _⟩ := hmutA.2.2 gzBlk hgz'
  have hsat3 := hsat5.of_blocks_eq (hall3 _)
  obtain ⟨m6, hw6, hsat6, hmutB⟩ := hsat3.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_null (ty := (CTy.int IntKind.u8).ptr))
  have hm6 : m6 = m4 := Option.some.inj (hw6.symm.trans hw4)
  subst m6
  let L0 : List (BlockId × Nat × Nat) := [(gw.gzBid, 48, 56), (gw.gzBid, 56, 64)]
  have heff04 : OSLocalEffect m m4 os os L0 (fun _ => False) (fun b => b = bid) (fun _ => False) :=
    (((((OSLocalEffect.of_malloc_ok (os := os) hle hge hlt2 hnone hsome hbp hbk hoth).mono
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ h => h) (fun _ h => h) (mr2 := L0)).step_range_mem hmutA (by simp [hgz']) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)).post_ext hle3 hall3).step_range_mem hmutB (by simp [hall3, hgz5])
        (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _))
  have hb6 : m4.blocks bid = some blk :=
    (hmutB.2.1 bid hgz_ne.symm).trans ((hall3 bid).trans ((hmutA.2.1 bid hgz_ne.symm).trans hsome))
  have hin6 := structAt_readField?_eq_i hsat6 rfl (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by vc_field_vals_tac)
  -- the failure block
  obtain ⟨cF, hcF, hsF, hrF, hpF, hvF, hpreF, hpostF⟩ : ∃ c : CallContract,
      (gzInitSpecs h userExt D).toContracts "free" = some c ∧ c.sym = "free" ∧ c.retTy = .void ∧
      c.paramTys = [.ptr .void] ∧ c.variadic = false ∧ c.pre = C99.Proof.VCGen.FreePre ∧ c.post = C99.Proof.VCGen.FreePost :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [gzInitOutFail, gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzwriteTU_fn_gz_init]
  simp only [List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hcF]
  refine ⟨hsF, hrF.symm, by rw [hpF], hvF.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat6 (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  rw [hpF, hvF]
  have hco : Sem.coerceCallArgs m4 [.ptr .void] false [(.ptr bid 0, (CTy.int IntKind.u8).ptr)] = some [.ptr bid 0] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, guard]
  erw [hco]
  refine ⟨by rw [hpreF]; exact Or.inr ⟨bid, rfl, blk, hb6, hbk⟩, fun rv m7 os7 hpo7 => ?_⟩
  rw [hpostF] at hpo7
  obtain ⟨_, hos7, hle7, _, hfr7⟩ := hpo7
  subst os7
  obtain ⟨hnone7, hoth7⟩ := hfr7 bid rfl
  have heffF := OSLocalEffect.of_free_heap (os := os) hle7 hb6 hbk hnone7 hoth7
  have heff0 : OSLocalEffect m m7 os os (L0 ++ []) (fun _ => False) (fun _ => False) (fun _ => False) :=
    osLE_drop_mb (((heff04.trans heffF).mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h.elim (fun ⟨h1, h2⟩ => (h2 h1).elim) False.elim)).congr_freed
      (fun b => ⟨fun h => h.elim False.elim (fun ⟨h1, h2⟩ => by subst h1; rw [hnone] at h2; cases h2), False.elim⟩))
      (fun b hb => hb.elim False.elim (fun hb => hb.elim False.elim (fun ⟨h1, _⟩ => h1)))
  have hL0 : ∀ r ∈ L0 ++ [], r.1 = gw.gzBid ∧ 48 ≤ r.2.1 ∧ r.2.2 ≤ 64 := by
    intro r hr
    simp only [L0, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, Nat.le_refl _, by show 56 ≤ 64; decide⟩
    · exact ⟨rfl, by show 48 ≤ 56; decide, Nat.le_refl _⟩
  try dsimp only
  have HE := gzInitErrRet h hlib hinv hmode hfresh hstr hsize0 heff0 hL0
  refine gzw_errRet_list h (fun sb hle base => ⟨(HE sb hle base).1, fun rv m2 os2 hp => ?_⟩)
  change k2.onReturn _ m2 os2
  rw [hk2]
  exact (HE sb hle base).2 rv m2 os2 hp

end Zlib.Proof

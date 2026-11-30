import Zlib.Proof.Gzwrite.Api.Write2
import Zlib.Proof.Gzwrite.Api.ErrLit
import Zlib.Proof.Gzwrite.Api.FlushTop

/-! # `gzwrite`, closed (`Zlib.Proof.GzwriteApiWrite3`)

`gzwa_write_lenErr`: the `(int)len < 0` exit block (`gz_error(state, Z_DATA_ERROR, "requested length does not fit
in int"); return 0;`) through `gzwa_errLit_step`; `gzwaWriteSpecC` / `gzwa_gzwrite_closed`: the body spec and
`ContractSafe` of `gzwrite`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

theorem gzwa_coerce_gz_error {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gzBid sb : BlockId) (ev : BitVec 32)
    {stateTy : CTy} :
    Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gzBid 0, stateTy), (.int .i32 ev, .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 ev, .ptr sb 0] := by
  have hcast : Sem.castVal m (.int .i32) (.int .i32 ev) = some (.int .i32 ev) := (vst_int (k := .i32) ev).castVal_self m
  rw [(gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq]
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, guard,
    Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure, List.take, List.drop]
  rw [hcast]; rfl

theorem gzwa_write_lenErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract) :
    GzwaWriteLenErrHyp prog gEnv m0 os0 contracts := by
  intro m os gw bufPtr len k m3 hinv0 _ F hrest3 hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F
  obtain ⟨⟨hlib3, _, _, _, _, hinv3, hmode3, hfresh3, _, hsv3, _, _, _, _, hms3⟩, _⟩ := F0
  have hstep3 : GzWriteStepPre prog gEnv m0 os0 m3 os { gw with msg? := none } :=
    ⟨hlib3, hinv3, hmode3, hfresh3, hsv3, hms3⟩
  dsimp only [gzwaWriteLenErrBlock, gzwaWriteTail, gzwriteTU_fn_gzwrite, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  (try dsimp only [CTy.unqual]); rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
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
  rw [gzwa_coerce_gz_error h userExt gw.gzBid sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep3 (ev := BitVec.ofInt 32 (-3)) (by decide) (by decide)
    "requested length does not fit in int" (by decide) (by decide) sb hle base
  refine ⟨Hpre, fun rv m4 os4 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  obtain ⟨hos4, nm, F4, _, hR4⟩ := Hpost rv m4 os4 hpo
  subst os4
  have Ff := gzw_frozenStepPost_trans F F4
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine vcReturn_int (k := .i32) rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil, List.map]
  rw [hk]
  try rw [hfs]
  refine ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => ?_⟩⟩
  cases gzWitness_eq_of_inv hb0 hi0 hinv0
  exact ⟨_, Ff, hR4 hrest3⟩

/-- `GzwaExtraWrite` is stable under callee stack slots. -/
theorem gzwa_extraWrite_mono {m_clean m : Mem} {os : OSState} {bs : List BlockId} (file : Val) (own : BlockSet)
    (args : List Val) (hslot : StackSlotExt bs m_clean m) (hx : GzwaExtraWrite file own m_clean os args) :
    GzwaExtraWrite file own m os args := by
  obtain ⟨b, l, ha, hd, hr⟩ := hx
  refine ⟨b, l, ha, hd, ?_⟩
  rcases hr with h1 | h1 | h1 | ⟨bb, off, blk, rfl, hb, hin, hby⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr ⟨bb, off, blk, rfl, hslot.blocks_eq_of_some hb, hin, hby⟩))

/-- Callee environment of `gzwrite`: `gz_error`, `gz_write`. -/
noncomputable def gzwaWriteSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (gz_errorCoreSpec h userExt).spec) Wc.spec

/-- **`gzwrite` body spec, closed** (parameters: `hW3` and the corrected `gz_write` spec). -/
noncomputable def gzwaWriteSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzwrite
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraWrite) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  have hlu_e : (gzwaWriteSpecs h userExt Wc).toContracts "gz_error" =
      some (gz_errorCoreSpec h userExt).spec.toCallContract := by
    have h1 : gzwaWriteSpecs h userExt Wc "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
      dsimp only [gzwaWriteSpecs]
      rw [SpecEnv.insert_ne _ _ (by rw [Wc.sym_eq]; decide)]
      exact (gz_errorCoreSpec h userExt).insert_lookup _
    simp [SpecEnv.toContracts, h1]
  have hlu_w : (gzwaWriteSpecs h userExt Wc).toContracts "gz_write" = some Wc.spec.toCallContract := by
    have h1 : gzwaWriteSpecs h userExt Wc "gz_write" = some Wc.spec := Wc.insert_lookup _
    simp [SpecEnv.toContracts, h1]
  gzwaSpecOfVC (gzwaWriteSpecs h userExt Wc) gzwriteTU_fn_gzwrite {} h.prog_fns_gzwrite
    (fun q hq => by simp only [gzwriteTU_fn_gzwrite, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)
    rfl (fun file own args hslot hx => gzwa_extraWrite_mono file own args hslot hx)
    (gzwa_write_vc h userExt _ hlu_e (gzwa_write_tail h HWr Wc hlu_w (gzwa_write_lenErr h userExt hlu_e)))

/-- **`gzwrite_safe`, closed** modulo `hW3`, `hW10` and the corrected `gz_write` spec. -/
theorem gzwa_gzwrite_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (Wc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzwrite_contract :=
  gzwa_gzwrite_safe h (gzwa_invStep hW10) (gzwaWriteSpecC h userExt HWr Wc)

end Zlib.Proof.GzwriteApi

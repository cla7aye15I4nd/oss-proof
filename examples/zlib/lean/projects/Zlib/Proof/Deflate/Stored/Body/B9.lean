import Zlib.Proof.Deflate.Stored.Body.B8

/-!
# `deflate_stored` segment 2b-ix: statement 18, `if (len) { read_buf(...); ... }` (`Zlib.Proof.DeflateStoredBodyB9`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsS18a : AnnStmt := .expr ((CExpr.var "read_buf").call
  [(CExpr.var "s").arrow "strm", ((CExpr.var "s").arrow "strm").arrow "next_out", CExpr.var "len"])
def dsS18b : AnnStmt := .expr (.assign .addEq (((CExpr.var "s").arrow "strm").arrow "next_out") (.var "len"))
def dsS18c : AnnStmt := .expr (.assign .subEq (((CExpr.var "s").arrow "strm").arrow "avail_out") (.var "len"))
def dsS18d : AnnStmt := .expr (.assign .addEq (((CExpr.var "s").arrow "strm").arrow "total_out") (.var "len"))

theorem dsS18_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsS18 prog gEnv m0 os0 = .ifStmt (.var "len") (.block [dsS18a, dsS18b, dsS18c, dsS18d]) none := rfl

theorem dsSpecs_readBuf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dsSpecs h userExt).toContracts "read_buf" = some (readBufSpec h userExt).spec.toCallContract := by
  have hsym : (readBufSpec h userExt).spec.sym = "read_buf" := (readBufSpec h userExt).sym_eq
  dsimp only [dsSpecs]
  rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

/-- `read_buf(s->strm, s->strm->next_out, len);` -/
theorem ds_readbuf_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid sb ob : BlockId} {soff ooff : Int64} {len : BitVec IntKind.u32.bits}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hlen : r.lookup "len" = some (.int .u32 len, .int .u32))
    (hreg : r.lookup "read_buf" = none) (hstk : stk.lookup "read_buf" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hno : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff))
    (hpre : ReadBufPre prog gEnv m0 os0 m os [.ptr sb soff, .ptr ob ooff, .int .u32 len])
    (hk : ∀ rv m' os', FrozenReadBufPost prog gEnv m0 os0 m os [.ptr sb soff, .ptr ob ooff, .int .u32 len]
      rv m' os' → Kc.normal (SymState.mk r stk m' os')) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r stk m os) dsS18a := by
  have hok := internalStateLayoutOK_of_init h
  let frb := readBufSpec h userExt
  unfold dsS18a
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg hstk (by decide) (by decide) h.prog_fnProtos_read_buf ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_readBuf]; dsimp only [CallSpec.toCallContract]
  refine ⟨frb.sym_eq, frb.retTy_eq.symm, by rw [frb.paramTys_eq], frb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_strm_ds h hsr List.not_mem_nil hstrm rfl (by decide) hno ?_
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlen, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco3 : ∀ t1 t2, Sem.coerceCallArgs m frb.spec.paramTys frb.spec.variadic
      [(Val.ptr sb soff, t1), (Val.ptr ob ooff, t2), (Val.int IntKind.u32 len, CTy.int IntKind.u32)] =
      some [.ptr sb soff, .ptr ob ooff, .int .u32 len] := by
    intro t1 t2
    rw [frb.paramTys_eq, frb.variadic_eq]
    simp [deflateTU_fn_read_buf, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed]
    exact congrArg _ (fw_ofNat_toNat32 _)
  rw [hco3]; dsimp only
  rw [frb.pre_eq, frb.post_eq]
  exact ⟨hpre, fun rv m' os' hpo => hk rv m' os' hpo⟩

end Zlib.Proof

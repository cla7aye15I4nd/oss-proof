import Zlib.Proof.Infback.Main.Main11

/-!
# `Zlib.Proof.InfbackMain12` — statement 13: `if (strm == Z_NULL || strm->state == Z_NULL) return Z_STREAM_ERROR;`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibNullCheckA : AnnStmt :=
  .ifStmt ((CExpr.binary BinOp.eq (CExpr.var "strm") (CExpr.lit 0)).logOr
      (CExpr.binary BinOp.eq ((CExpr.var "strm").arrow "state") (CExpr.lit 0)))
    (.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 2)).paren)) none

theorem ibNullCheckA_erase : ibNullCheckA.erase = infbackFnStmts[13]! := rfl

/-- `strm == Z_NULL`: the `return Z_STREAM_ERROR;` arm. -/
theorem vc_null_check_null {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {a1 a2 a3 a4 : Val}
    (hregs : regs = ibDeclRegs ++ ibParamRegs [.null, a1, a2, a3, a4])
    (hret : kp.onReturn (.int .i32 (BitVec.ofInt 32 (-2))) (SymState.exitFn ⟨regs, stk, mem, os⟩) os) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      ibNullCheckA := by
  subst hregs
  unfold ibNullCheckA
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk]
  vc_unfold_to_loop
  rw [show (ibDeclRegs ++ ibParamRegs [Val.null, a1, a2, a3, a4]).lookup "strm" = some (Val.null, _) from rfl,
    vcVarCont_some]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  exact ⟨fun _ => ⟨fun _ => ⟨⟨by decide, by decide⟩, hret⟩, fun h => (h (by decide)).elim⟩,
    fun h => (h (by decide)).elim⟩

/-- `strm != Z_NULL`, `strm->state != Z_NULL`: falls through. -/
theorem vc_null_check_ptr {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {kp : ContPost} {regs : RegEnv} {stk : Env} {mem : Mem} {os : OSState} {a1 a2 a3 a4 : Val}
    {sb st : BlockId} {soff : Int64}
    (hregs : regs = ibDeclRegs ++ ibParamRegs [.ptr sb soff, a1, a2, a3, a4])
    (hok : StructLayoutOK prog.tags zStreamSchema)
    (hst : readField? prog.tags mem (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0))
    (hblk : ∃ blk, mem.blocks sb = some blk)
    (hk : kp.normal ⟨regs, stk, mem, os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨regs, stk, mem, os⟩
      ibNullCheckA := by
  subst hregs
  unfold ibNullCheckA
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk]
  vc_unfold_to_loop
  rw [show (ibDeclRegs ++ ibParamRegs [Val.ptr sb soff, a1, a2, a3, a4]).lookup "strm" =
    some (Val.ptr sb soff, _) from rfl, vcVarCont_some]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  refine ⟨fun h => (h rfl).elim, fun _ => ?_⟩
  rw [vcExprR_arrow_mk, vcExprR_var_mk, show (ibDeclRegs ++ ibParamRegs [Val.ptr sb soff, a1, a2, a3, a4]).lookup "strm" =
    some (Val.ptr sb soff, _) from rfl, vcVarCont_some]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "state" =
      some (56, .ptr (.structTy "internal_state")) :=
    hok.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd := readVal_of_readField?_schema hok rfl
    (by zlib_schema_field_tac : zStreamSchema.field? "state" = some _) hst
  have hrd' : Sem.readVal prog.tags mem sb (Int64.ofInt (soff.toInt + ((56 : Nat) : Int))) (.ptr (.structTy "internal_state")) =
      some (.ptr st 0) := hrd
  rw [hrd']
  refine ⟨rfl, hblk, (fun _ hp => by cases hp), ?_⟩
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  exact ⟨fun h => (h rfl).elim, fun _ => ⟨fun h => (h rfl).elim, fun _ => hk⟩⟩

end Zlib.Proof.Infback

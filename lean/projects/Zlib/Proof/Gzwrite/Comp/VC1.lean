import Zlib.Proof.Gzwrite.Comp.Spec
import Zlib.Proof.Gzwrite.Vacate.VC1

/-! # `gz_comp`, segment 1: declarations and top-level assembly (`Zlib.Proof.GzwriteCompVC1`)

`int ret, writ; unsigned have, put, max = ((unsigned)-1 >> 2) + 1; z_streamp strm = &(state->strm);`
proved for any annotation config; `GzCompBodyVC` is the VC of the rest of the body. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcExprR_gzw_max {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u32 (BitVec.ofNat 32 (2 ^ 30))) (.int .u32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.binary .add (.paren (.binary .shr (.cast (.int .u32) (.unary .neg (.lit 1))) (.lit 2))) (.lit 1)) K := by
  unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR; unfold vcExprR
  unfold vcExprR; unfold vcExprR
  dsimp only [vcUnary, vcCast, vcPureCast?, vcBinary, Sem.ofIntCast, vcIntUnOp, vcIntBinOp, valIntNum,
    CTy.intKind?, CTy.unqual, CTy.isVoid]
  simp (config := { decide := true }) only [IntKind.promote, IntKind.signed, IntKind.usualArith, IntKind.rank,
    IntKind.bits, CTy.unqual, BitVec.toInt_ofInt, ↓reduceIte, true_and]
  exact hk

def gzCompBodyList (cfg : AnnConfig) : List AnnStmt :=
  match annotateCStmt cfg gzwriteTU_fn_gz_comp.body with
  | .block l => l
  | _ => []

/-- Registers after the declarations. -/
abbrev gzCompRegs (gz : BlockId) (flush : BitVec 32) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("max", .int .u32 (BitVec.ofNat 32 (2 ^ 30)), .int .u32),
   ("put", .undef, .int .u32), ("have", .undef, .int .u32), ("writ", .undef, .int .i32),
   ("ret", .undef, .int .i32), ("flush", .int .i32 flush, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

/-- Remaining VC of `gz_comp` after the declarations. -/
def GzCompRestVC (cfg : AnnConfig) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) (flush : BitVec 32) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 2)
    { regs := gzCompRegs gz flush, stack := [], mem := m, os := os } ((gzCompBodyList cfg).drop 3)

theorem gzComp_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    {flush : BitVec 32} (hstk : cfg.stkVars = [])
    (H : GzCompRestVC cfg prog contracts gEnv k m os gz flush) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzwriteTU_fn_gz_comp m os [.ptr gz 0, .int .i32 flush])
      (annotateCStmt cfg gzwriteTU_fn_gz_comp.body) := by
  unfold GzCompRestVC gzCompBodyList at H
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState] at H ⊢
  simp only [hstk, List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length,
    List.drop] at H ⊢
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, List.any, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl,
    of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  simp only [List.map, vcDeclList_reg_none_mk]
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl,
    of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, ?_⟩
  rw [vcDeclList_reg_expr_mk]
  refine vcExprR_gzw_max ?_
  refine vcCast_int rfl ?_
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, vst_int _, ?_⟩
  intro bv hbv
  subst hbv
  rw [vcDeclList_nil_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_addrOf_mk, vcExprL_paren_mk,
    vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwStrmTy.stripConst (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _),
    by rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [vcDeclList_nil_mk]
  exact H

end Zlib.Proof

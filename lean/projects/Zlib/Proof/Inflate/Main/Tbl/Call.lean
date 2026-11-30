import Zlib.Proof.Inflate.Main.Tbl.Lenlens
import Zlib.Proof.Infback.Modes.Table.Table11

/-!
# `Zlib.Proof.InflateMainTblCall` — `ret = inflate_table(CODES, ...)` at the VC level

`tl_vc_codes_call`: item 109 of LENLENS against the frozen `inflate_table` contract
(`IfHasContract`, discharged by `ctx.hasContract_table`), port of `InfbackModesTable7.vc_codes_call`
with `IfCore`.  Pre / post facts are parameters (`hpre`, `hk`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

def tlA106 : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "next") (.arrow (.var "state") "codes"))
def tlA107 : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "lencode")
    (.assign .eq (.arrow (.var "state") "distcode")
      (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next")))))
def tlA108 : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "lenbits") (.lit 7))
def tlCodesCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "CODES", .arrow (.var "state") "lens", .lit 19,
     .addrOf (.paren (.arrow (.var "state") "next")), .addrOf (.paren (.arrow (.var "state") "lenbits")),
     .arrow (.var "state") "work"])

theorem tl_segA_eq : tlSegA = [tlA106, tlA107, tlA108, .expr tlCodesCallE] := rfl

def tlCodesArgs (ctx : IfCtx) : List Val :=
  [.int .u32 0, .ptr ctx.iw.stBid (Int64.ofNat 168), .int .u32 19,
   .ptr ctx.iw.stBid (Int64.ofNat 160), .ptr ctx.iw.stBid (Int64.ofNat 136),
   .ptr ctx.iw.stBid (Int64.ofNat 808)]

theorem tl_read_state_arr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat}
    {elt : CTy} {n : Option Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .array elt n))
    (hmv : "state" ∉ mv)
    (hK : K (.ptr ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))) (CTy.array elt n).decay s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  exact hK

theorem tl_fl_arr (ctx : IfCtx) (fld : String) (off sz : Nat) (elt : CTy) (n : Nat) (al : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .array elt (some n), sz, al⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .array elt (some n)) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

/-- `ret = inflate_table(CODES, state->lens, 19, &(state->next), &(state->lenbits), state->work);` -/
theorem tl_vc_codes_call {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inftrees.inftreesTU_fn_inflate_table
      (InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hc : IfCore ctx rv sf sv s)
    (hpre : InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (tlCodesArgs ctx))
    (hk : ∀ rv' m' os', FrozenInflateTablePost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
        (tlCodesArgs ctx) rv' m' os' →
      ∃ r : BitVec 32, rv' = .int .i32 r ∧
        k.normal ⟨mkIfRegs ctx { rv with ret := .int .i32 r }, ctx.stkEnv, m', os'⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr tlCodesCallE) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  subst hos0
  unfold tlCodesCallE
  have hlu_ret : (mkIfRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_ret, vcDiscardAssignVarCont_some,
    vcExprR_call_mk]
  have hproto : ctx.prog.fnProtos "inflate_table" =
      some (fnDefSig Zlib.Inftrees.inftreesTU_fn_inflate_table) := ctx.h.prog_fnProtos_inflate_table
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ := hcon
  try dsimp only [fnDefSig, CTy.unqual]
  have hc_lu' : contracts "inflate_table" = some c := hc_lu
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], hc_var.symm, ?_⟩
  -- argument 1: `CODES`
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  have hlu_c : (mkIfRegs ctx rv).lookup "CODES" = none := rfl
  have hlu_cs : ctx.stkEnv.lookup "CODES" = none := rfl
  have hlu_cb : ctx.baseEnv.lookup "CODES" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hen : Sem.enumConst? ctx.prog.tags "CODES" = some 0 := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_CODES
  rw [hlu_c, vcVarCont_none]
  try dsimp only
  rw [hlu_cs]
  try dsimp only
  rw [hlu_cb]
  try dsimp only
  rw [hen]
  try dsimp only
  -- argument 2: `state->lens`
  rw [vcCallArgs_cons_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    (by simp) ?_
  -- argument 3: `19`
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk]
  -- argument 4: `&(state->next)`
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_next]
  try dsimp only
  -- argument 5: `&(state->lenbits)`
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk,
    hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)]
  try dsimp only
  -- argument 6: `state->work`
  rw [vcCallArgs_cons_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "work" 808 576 (.int .u16) 288 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hpt' : c.paramTys = [CTy.typedef "codetype" (.int .u32), (CTy.int .u16).ptr, .int .u32,
      codeCTy.ptr.ptr, (CTy.int .u32).ptr, (CTy.int .u16).ptr] := hc_ptys
  have hvar' : c.variadic = false := hc_var
  rw [hpt', hvar']
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  have e160 : Int64.ofInt ((0 : Int64).toInt + (160 : Nat)) = Int64.ofNat 160 := rfl
  have e136 : Int64.ofInt ((0 : Int64).toInt + (136 : Nat)) = Int64.ofNat 136 := rfl
  have e808 : Int64.ofInt ((0 : Int64).toInt + (808 : Nat)) = Int64.ofNat 808 := rfl
  rw [e168, e160, e136, e808]
  erw [Zlib.Proof.Infback.ib_coerce_table (c0 := 0) (c1 := 19) (by decide) (by decide)]
  try dsimp only
  have hargs : [Val.int .u32 (BitVec.ofNat 32 0), .ptr ctx.iw.stBid (Int64.ofNat 168),
      .int .u32 (BitVec.ofNat 32 19), .ptr ctx.iw.stBid (Int64.ofNat 160),
      .ptr ctx.iw.stBid (Int64.ofNat 136), .ptr ctx.iw.stBid (Int64.ofNat 808)] = tlCodesArgs ctx := rfl
  rw [hargs]
  refine ⟨hc_pre m _ hpre, fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  obtain ⟨r, hrv, hkn⟩ := hk rv' m' os' hpo
  subst hrv
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_ret, vcDiscardAssignStepCont_some]
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by trivial, ⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst bv
  have hr : BitVec.ofInt 32 r.toInt = r := BitVec.ofInt_toInt
  erw [hr]
  exact hkn

end Zlib.Proof.InflateMain.Tbl

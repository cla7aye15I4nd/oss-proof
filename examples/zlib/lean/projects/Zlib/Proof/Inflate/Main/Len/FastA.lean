import Zlib.Proof.Inflate.Main.Len.All

/-!
# `Zlib.Proof.InflateMainLenFastA` — the `inflate_fast` path: shape and the call

`lnFastAnn`: the annotated fast-path body (erases to `lnFastBodyRaw`).
`ln_vc_fast_call`: `inflate_fast(strm, out);` through the contract (port of
`InfbackModesLen27.vc_call_inflate_fast`).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (strmParamTy)

set_option maxRecDepth 200000

def lnRestoreAnn : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put")),
      .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left")),
      .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
      .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
      .expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold")),
      .expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits")) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def lnLoadAnn : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out")),
      .expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out")),
      .expr (.assign .eq (.var "next") (.arrow (.var "strm") "next_in")),
      .expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in")),
      .expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold")),
      .expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits")) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def lnFastCallE : CExpr := .call (.var "inflate_fast") [.var "strm", .var "out"]

def lnTypeBack : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "mode") (.var "TYPE"))
    (.expr (.assign .eq (.arrow (.var "state") "back") (.unary .neg (.lit 1)))) none

def lnFastAnn : AnnStmt :=
  .block [lnRestoreAnn, .expr lnFastCallE, lnLoadAnn, lnTypeBack, .breakStmt]

theorem ln_erase_fast : lnFastAnn.erase = lnFastBodyRaw := rfl

theorem ln_fast_nolbl : ∀ lbl, AnnStmt.annHasLabel lbl lnFastAnn = false := fun _ => rfl

def lnFastArgs (ctx : IfCtx) (rv : IfRegs) : List Val := [ctx.strm, .int .u32 (BitVec.ofNat 32 rv.out)]

theorem ln_vc_fast_call {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hcon : IfHasContract contracts ctx.osIn Zlib.Inffast.inffastTU_fn_inflate_fast
      (InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0) (FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0))
    (hc : IfCore ctx rv sf sv { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hpre : InflateFastPre ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (lnFastArgs ctx rv))
    (hk : ∀ rv' m' os', FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os (lnFastArgs ctx rv) rv' m' os' →
      k.normal { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv
      (.int .i32) k { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr lnFastCallE) := by
  have hos0 : os = ctx.osIn := hc.frame.os_eq
  subst hos0
  unfold lnFastCallE
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  have hproto : ctx.prog.fnProtos "inflate_fast" =
      some (fnDefSig Zlib.Inffast.inffastTU_fn_inflate_fast) :=
    (congrFun ctx.h.base.prog_fnProtos_eq "inflate_fast").trans prog0_fnProtos_inflate_fast
  refine if_var_fnProto rfl rfl (by decide) (by decide) (by decide) hproto ?_
  obtain ⟨c, hc_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ := hcon
  dsimp only [fnDefSig, CTy.unqual]
  have hc_lu' : contracts "inflate_fast" = some c := hc_lu
  rw [hc_lu']
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], hc_var.symm, ?_⟩
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (ctx.strm, strmParamTy) := rfl
  have hlu_o : (mkIfRegs ctx rv).lookup "out" = some (.int .u32 (BitVec.ofNat 32 rv.out), .int .u32) := rfl
  unfold vcCallArgs; rw [vcExprR_var_mk, hlu_strm, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  rw [vcExprR_var_mk, hlu_o, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hc_ptys, hc_var]
  have hco : Sem.coerceCallArgs m (Zlib.Inffast.inffastTU_fn_inflate_fast.params.map (·.ty))
      Zlib.Inffast.inffastTU_fn_inflate_fast.variadic
      [(ctx.strm, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr),
       (.int .u32 (BitVec.ofNat 32 rv.out), CTy.int .u32)] =
      some (lnFastArgs ctx rv) := by
    simp [Zlib.Inffast.inffastTU_fn_inflate_fast, lnFastArgs, IfCtx.strm, Sem.coerceCallArgs,
      Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind, IntKind.signed]
    first
      | rfl
      | (simp only [Sem.ofIntCast]; rw [BitVec.ofInt_natCast]
         change Val.int IntKind.u32 (BitVec.ofNat 32 (BitVec.ofNat 32 rv.out).toNat) = _
         rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  erw [hco]
  refine ⟨hc_pre m _ hpre, fun rv' m' os' hpo => ?_⟩
  rw [hc_post] at hpo
  exact hk rv' m' os' hpo

end Zlib.Proof.InflateMain.Len

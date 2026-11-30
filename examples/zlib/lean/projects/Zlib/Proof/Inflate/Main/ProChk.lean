import Zlib.Proof.Inflate.Main.ProRet
import Zlib.Proof.Inflate.Main.Pro1

/-!
# `Zlib.Proof.InflateMainProChk` — statement 15: the entry check

`if (inflateStateCheck(strm) || strm->next_out == Z_NULL ||
     (strm->next_in == Z_NULL && strm->avail_in != 0)) return Z_STREAM_ERROR;`
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- Generic `return -n;` (any base environment). -/
theorem ifk_return_neg_lit {prog : Prog} {strict : Bool} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {k : ContPost} {n : Nat} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hn : n < 2 ^ 31) (hrange : IntKind.i32.inRange (-(n : Int)) = true)
    (hk : k.onReturn (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) s.exitFn s.os) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) k s
      (.returnStmt (some (.paren (.unary .neg (.lit n .i32 sfx lb raw))))) := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  rw [vcUnary_int_mk]
  have hv : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = (n : Int) := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  dsimp only [vcUnBody]
  rw [hv]
  refine ⟨fun _ => hrange, ?_⟩
  split
  · rename_i h; exact absurd h (by decide)
  change vcCast _ (.int .i32) (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) _
  rw [vcCast_i32_id]
  exact hk

private theorem ifk_br_one {Kt Kf : Prop} (h : Kt) : vcBranch (.int .i32 1) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun _ => h, fun hn => absurd (by decide) hn⟩

private theorem ifk_br_zero {Kt Kf : Prop} (h : Kf) : vcBranch (.int .i32 0) Kt Kf := by
  unfold vcBranch vcTruthy; exact ⟨fun hn => absurd rfl hn, fun _ => h⟩

private theorem ifk_br_bool {b : Bool} {Kt Kf : Prop} (ht : b = true → Kt) (hf : b = false → Kf) :
    vcBranch (.int .i32 (if b then 1 else 0)) Kt Kf := by
  cases b
  · exact ifk_br_zero (hf rfl)
  · exact ifk_br_one (ht rfl)

/-- `p == 0` for a pointer-typed `p` (null or pointer). -/
private theorem ifk_vcBinary_ptr_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t : CTy}
    {p : Val} (hp : p = .null ∨ ∃ b o, p = .ptr b o) {K : Val → CTy → Prop}
    (hK : K (.int .i32 (if p = .null then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq p (.ptr t) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K := by
  rcases hp with rfl | ⟨b, o, rfl⟩
  · simpa [vcBinary, vcPtrEqBool?, CTy.isPtr, CTy.intKind?, CTy.unqual, isFnCTy] using hK
  · simpa [vcBinary, vcPtrEqBool?, CTy.isPtr, CTy.intKind?, CTy.unqual, isFnCTy] using hK

private theorem ifk_var_proto {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {rt : CTy} {ptys : List CTy} {va : Bool}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none) (hstk : s.stack.lookup x = none) (hbase : baseEnv.lookup x = none)
    (henum : Sem.enumConst? prog.tags x = none)
    (hproto : prog.fnProtos x = some (rt, ptys, va))
    (hk : K (.fnPtr x) (.fnPtr rt ptys va) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.var x) K := by
  unfold vcExprR
  rw [hreg, hstk, hbase, henum, hproto]
  exact hk

/-- The condition of statement 15. -/
def ifChkC : CExpr :=
  .logOr (.logOr (.call (.var "inflateStateCheck") [.var "strm"])
      (.binary .eq (.arrow (.var "strm") "next_out") (.lit 0)))
    (.paren (.logAnd (.binary .eq (.arrow (.var "strm") "next_in") (.lit 0))
      (.binary .ne (.arrow (.var "strm") "avail_in") (.lit 0))))

def ifChkAnn : AnnStmt := .ifStmt ifChkC (.returnStmt (some (.paren (.unary .neg (.lit 2))))) none

theorem ifChkAnn_erase : ifChkAnn.erase = inflateFnStmts[15]! := rfl

/-- The `inflateStateCheck(strm)` call returning `r` (value `.int .i32 r`) with unchanged blocks. -/
theorem ifk_chk_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {contracts : ContractEnv}
    {baseEnv : Env} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {strmPtr : Val} {c : CallContract}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : R.lookup "strm" = some (strmPtr, strmParamTy))
    (hreg : R.lookup "inflateStateCheck" = none) (hstk : stk.lookup "inflateStateCheck" = none)
    (hbase : baseEnv.lookup "inflateStateCheck" = none)
    (hs : strmPtr = .null ∨ ∃ b o, strmPtr = .ptr b o)
    (hc_lu : contracts "inflateStateCheck" = some c)
    (hc_sym : c.sym = "inflateStateCheck")
    (hc_ret : c.retTy = inflateTU_fn_inflateStateCheck.retTy)
    (hc_ptys : c.paramTys = inflateTU_fn_inflateStateCheck.params.map (·.ty))
    (hc_var : c.variadic = false)
    (hc_pre : c.pre m os [strmPtr])
    (hc_post : ∀ rv m' os', c.post m os [strmPtr] rv m' os' →
      InflateStateCheckPost prog gEnv m0 os0 m os [strmPtr] rv m' os')
    (hk : ∀ rv m', InflateStateCheckPost prog gEnv m0 os0 m os [strmPtr] rv m' os →
      K rv c.retTy ⟨R, stk, m', os⟩ [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv ⟨R, stk, m, os⟩ [] []
      (.call (.var "inflateStateCheck") [.var "strm"]) K := by
  rw [vcExprR_call_mk]
  refine ifk_var_proto hreg hstk hbase (by rw [h.base.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))
    h.prog_fnProtos_inflateStateCheck ?_
  try dsimp only [fnDefSig, CTy.unqual]
  rw [hc_lu]
  refine ⟨hc_sym, hc_ret.symm, by rw [hc_ptys], by rw [hc_var]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  have hnu : strmPtr ≠ .undef := by rcases hs with rfl | ⟨b, o, rfl⟩ <;> exact Val.noConfusion
  refine ⟨by decide, by simp, ⟨hnu, ?_⟩⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hc_ptys, hc_var]
  have hco : Sem.coerceCallArgs m (inflateTU_fn_inflateStateCheck.params.map (·.ty)) false
      [(strmPtr, strmParamTy.decay)] = some [strmPtr] := by
    refine coerceCallArgs_singleton_scalar ?_
    rcases hs with rfl | ⟨b, o, rfl⟩
    · simp [ValScalarTyped, CTy.unqual]
    · simp [ValScalarTyped, CTy.unqual]
  erw [hco]
  refine ⟨hc_pre, fun rv m' os' hpo => ?_⟩
  have hpo' := hc_post rv m' os' hpo
  have hos : os' = os := hpo'.2.1
  subst hos
  exact hk rv m' hpo'

private theorem ifk_ne0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {bv : BitVec 32}
    {K : Val → CTy → Prop}
    (h0 : bv.toNat = 0 → K (.int .i32 0) (.int .i32))
    (h1 : bv.toNat ≠ 0 → K (.int .i32 1) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 bv) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K := by
  show (vcIntBinOp .ne .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits 0)).1 ∧
    K (vcIntBinOp .ne .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits 0)).2.1
      (vcIntBinOp .ne .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits 0)).2.2
  refine ⟨trivial, ?_⟩
  by_cases hz : bv.toNat = 0
  · have := h0 hz
    have hb : bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    subst hb
    exact this
  · have := h1 hz
    have e1 : (vcIntBinOp .ne .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits 0)).2.1 =
        .int .i32 (if Sem.cmpOrd .ne ((BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat : Int)
          ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits 0).toInt)).toNat : Int)
          then 1 else 0) := rfl
    have e2 : (vcIntBinOp .ne .u32 bv .i32 (BitVec.ofInt IntKind.i32.bits 0)).2.2 = .int .i32 := rfl
    rw [e1, e2]
    have hz' : ((BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat : Int) ≠
        ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits 0).toInt)).toNat : Int) := by
      have hb0 : (BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits 0).toInt)).toNat = 0 := by
        decide
      have hb1 : (BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat = bv.toNat := by
        change (BitVec.ofInt 32 (bv.toNat : Int)).toNat = bv.toNat
        rw [BitVec.toNat_ofInt]; have := bv.isLt; omega
      rw [hb0, hb1]; exact_mod_cast hz
    have hc : Sem.cmpOrd .ne ((BitVec.ofInt IntKind.u32.bits (bv.toNat : Int)).toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits ((BitVec.ofInt IntKind.i32.bits 0).toInt)).toNat : Int) = true := by
      simp only [Sem.cmpOrd, bne_iff_ne, ne_eq, decide_eq_true_eq]; exact hz'
    rw [hc]
    exact this

/-- Statement 15 with a non-null `strm` (valid state: `inflateStateCheck` returns 0). -/
theorem vc_if_chk_ptr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {strict : Bool}
    {contracts : ContractEnv} {baseEnv : Env} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {kp : ContPost} {sb : BlockId} {soff : Int64} {c : CallContract}
    {nextOut nextIn : Val} {bvA : BitVec 32}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : R.lookup "strm" = some (.ptr sb soff, strmParamTy))
    (hreg : R.lookup "inflateStateCheck" = none) (hstk : stk.lookup "inflateStateCheck" = none)
    (hbase : baseEnv.lookup "inflateStateCheck" = none)
    (hc_lu : contracts "inflateStateCheck" = some c)
    (hc_sym : c.sym = "inflateStateCheck")
    (hc_ret : c.retTy = inflateTU_fn_inflateStateCheck.retTy)
    (hc_ptys : c.paramTys = inflateTU_fn_inflateStateCheck.params.map (·.ty))
    (hc_var : c.variadic = false)
    (hc_pre : c.pre m os [.ptr sb soff])
    (hc_post : ∀ rv m' os', c.post m os [.ptr sb soff] rv m' os' →
      InflateStateCheckPost prog gEnv m0 os0 m os [.ptr sb soff] rv m' os')
    (hno : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (hni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (hai : readField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some (.int .u32 bvA))
    (hret : ∀ m', MemBlocksUnchanged m m' →
      kp.onReturn (.int .i32 (BitVec.ofInt 32 (-((2 : Nat) : Int)))) (⟨R, stk, m', os⟩ : SymState).exitFn os)
    (hnorm : ∀ m', MemBlocksUnchanged m m' → nextOut ≠ .null → (nextIn = .null → bvA.toNat = 0) →
      kp.normal ⟨R, stk, m', os⟩) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨R, stk, m, os⟩ ifChkAnn := by
  have hok := zStreamLayoutOK_of_init h
  unfold ifChkAnn ifChkC
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk]
  refine ifk_chk_call h hlu hreg hstk hbase (Or.inr ⟨sb, soff, rfl⟩) hc_lu hc_sym hc_ret hc_ptys hc_var
    hc_pre hc_post (fun rv m' hpo => ?_)
  obtain ⟨hU, _, _, sp, hsp, hor⟩ := hpo
  have hsp' : sp = .ptr sb soff := by simp only [List.cons.injEq, and_true] at hsp; exact hsp.symm
  subst hsp'
  have hrv : rv = .int .i32 0 := by
    rcases hor with ⟨hn, _⟩ | ⟨_, hr⟩
    · cases hn
    · exact hr
  subst hrv
  have hbl := hU.2
  have hno' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nextOut :=
    (readField?_congr_block _ (hbl sb)).trans hno
  have hni' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nextIn :=
    (readField?_congr_block _ (hbl sb)).trans hni
  have hai' : readField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some (.int .u32 bvA) :=
    (readField?_congr_block _ (hbl sb)).trans hai
  have hthen : vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨R, stk, m', os⟩
      (.returnStmt (some (.paren (.unary .neg (.lit 2))))) :=
    ifk_return_neg_lit (n := 2) (by decide) (by decide) (hret m' hU)
  have hshape := fun {v : Val} {t : CTy} {b : BlockId} {o : Int64}
      (hrd : Sem.readVal prog.tags m' b o (.ptr t) = some v) => readVal_ptr_shape' hrd
  refine ifk_br_zero ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "next_out")
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) (schema := zStreamSchema) (pty := strmParamTy) (mv := []) (s := ⟨R, stk, m', os⟩) hok hlu (hrf := hno') (hk := ?_)
  rw [vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast, CTy.decay]
  have hsno : nextOut = .null ∨ ∃ b o, nextOut = .ptr b o :=
    hshape (readVal_of_readField?_schema hok rfl (by zlib_schema_field_tac) hno')
  refine ifk_vcBinary_ptr_eq0 hsno ?_
  by_cases hnull : nextOut = .null
  · simp only [hnull, ↓reduceIte]
    refine ifk_br_one (ifk_br_one (ifk_br_one hthen))
  · simp only [hnull, ↓reduceIte]
    refine ifk_br_zero (ifk_br_zero ?_)
    rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "next_in")
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) (schema := zStreamSchema) (pty := strmParamTy) (mv := []) (s := ⟨R, stk, m', os⟩) hok hlu (hrf := hni') (hk := ?_)
    rw [vcExprR_lit_mk]
    dsimp only [Sem.ofIntCast, CTy.decay]
    have hsni : nextIn = .null ∨ ∃ b o, nextIn = .ptr b o :=
      hshape (readVal_of_readField?_schema hok rfl (by zlib_schema_field_tac) hni')
    refine ifk_vcBinary_ptr_eq0 hsni ?_
    by_cases hinull : nextIn = .null
    · simp only [hinull, ↓reduceIte]
      refine ifk_br_one ?_
      rw [vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in")
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) (schema := zStreamSchema) (pty := strmParamTy) (mv := []) (s := ⟨R, stk, m', os⟩) hok hlu (hrf := hai') (hk := ?_)
      rw [vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast, CTy.decay]
      refine ifk_ne0 ?_ ?_
      · intro hz
        exact ifk_br_zero (ifk_br_zero (ifk_br_zero (hnorm m' hU hnull (fun _ => hz))))
      · intro _
        exact ifk_br_one (ifk_br_one (ifk_br_one hthen))
    · simp only [hinull, ↓reduceIte]
      exact ifk_br_zero (ifk_br_zero (ifk_br_zero (hnorm m' hU hnull (fun h => absurd h hinull))))

/-- Statement 15 with `strm == Z_NULL` (`inflateStateCheck` returns 1). -/
theorem vc_if_chk_null {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {strict : Bool}
    {contracts : ContractEnv} {baseEnv : Env} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {kp : ContPost} {c : CallContract}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hlu : R.lookup "strm" = some (.null, strmParamTy))
    (hreg : R.lookup "inflateStateCheck" = none) (hstk : stk.lookup "inflateStateCheck" = none)
    (hbase : baseEnv.lookup "inflateStateCheck" = none)
    (hc_lu : contracts "inflateStateCheck" = some c)
    (hc_sym : c.sym = "inflateStateCheck")
    (hc_ret : c.retTy = inflateTU_fn_inflateStateCheck.retTy)
    (hc_ptys : c.paramTys = inflateTU_fn_inflateStateCheck.params.map (·.ty))
    (hc_var : c.variadic = false)
    (hc_pre : c.pre m os [.null])
    (hc_post : ∀ rv m' os', c.post m os [.null] rv m' os' →
      InflateStateCheckPost prog gEnv m0 os0 m os [.null] rv m' os')
    (hret : ∀ m', MemBlocksUnchanged m m' →
      kp.onReturn (.int .i32 (BitVec.ofInt 32 (-((2 : Nat) : Int)))) (⟨R, stk, m', os⟩ : SymState).exitFn os) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv (.int .i32) kp ⟨R, stk, m, os⟩ ifChkAnn := by
  unfold ifChkAnn ifChkC
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_logOr_mk]
  refine ifk_chk_call h hlu hreg hstk hbase (Or.inl rfl) hc_lu hc_sym hc_ret hc_ptys hc_var
    hc_pre hc_post (fun rv m' hpo => ?_)
  obtain ⟨hU, _, _, sp, hsp, hor⟩ := hpo
  have hsp' : sp = .null := by simp only [List.cons.injEq, and_true] at hsp; exact hsp.symm
  subst hsp'
  have hrv : rv = .int .i32 1 := by
    rcases hor with ⟨_, hr⟩ | ⟨⟨iw, hiw⟩, _⟩
    · exact hr
    · exfalso; have := hiw.2.2.1; simp [readField?] at this
  subst hrv
  exact ifk_br_one (ifk_br_one (ifk_br_one (ifk_return_neg_lit (n := 2) (by decide) (by decide) (hret m' hU))))

end Zlib.Proof.InflateMain

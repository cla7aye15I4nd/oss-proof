import Zlib.Proof.Gzread.Dc.IterD
import Zlib.Proof.Gzread.Look.VC.VC20

/-! # `gz_decomp` iteration, segment (d3): the `Z_DATA_ERROR` test (`Zlib.Proof.GzreadDcIterE`)

`if (ret == Z_DATA_ERROR) { if (state->junk == 1) { strm->avail_in = 0; state->eof = 1; state->how = LOOK;
ret = Z_OK; break; } gz_error(state, Z_DATA_ERROR, strm->msg == NULL ? "compressed data error" : strm->msg);
break; }` -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzdZ : Int64 := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))

/-- The junk-trailer block `{ strm->avail_in = 0; state->eof = 1; state->how = LOOK; ret = Z_OK; break; }`. -/
theorem gzd_junkBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {zvals : FieldVals}
    (hz : StructAt prog.tags m gz gzdZ zStreamSchema true zvals)
    (H : ∀ m1, StructAt prog.tags m1 gz gzdZ zStreamSchema true
        (zvals.set "avail_in" (.int .u32 (BitVec.ofInt 32 0))) → MemMutRange m m1 gz 144 148 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true (vals1.set "eof" (.int .i32 (BitVec.ofInt 32 1))) →
          MemMutRange m1 m2 gz 88 92 →
          ∀ m3, StructAt prog.tags m3 gz 0 gzStateSchema true
              ((vals1.set "eof" (.int .i32 (BitVec.ofInt 32 1))).set "how" (.int .i32 (BitVec.ofInt 32 0))) →
            MemMutRange m2 m3 gz 72 76 →
            K.onBreak
              { regs := gzrDecompRegs gz had (.int .i32 (BitVec.ofInt 32 0)), stack := [], mem := m3, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os }
      (.block [.expr (.assign .eq (.arrow (.var "strm") "avail_in") (.lit 0)),
        .expr (.assign .eq (.arrow (.var "state") "eof") (.lit 1)),
        .expr (.assign .eq (.arrow (.var "state") "how") (.lit 0 .i32 .none .dec (some "LOOK"))),
        .expr (.assign .eq (.var "ret") (.lit 0)), .breakStmt]) := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m1 _ hz1 hmm1 => ?_⟩
  obtain ⟨vals1, hsat1, Hk⟩ := H m1 hz1 hmm1
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat1
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m2 _ hsat2 hmm2 => ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat2
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun m3 _ hsat3 hmm3 => ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  rw [vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  dsimp only
  rw [gzd_exitBlockR]
  exact Hk m2 hsat2 hmm2 m3 hsat3 hmm3


theorem gzd_coerce_ptr_m3 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-3)), .int .i32), (.ptr sb 0, .ptr (.int .i8))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzd_vcBinary_null_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t : CTy} {K : Val → CTy → Prop}
    (hk : K (.int .i32 1) (.int .i32)) :
    vcBinary cfg tags m .eq .null (.ptr t) (Sem.ofIntCast .i32 0) (.int .i32) K := by
  simp [vcBinary, vcPtrEqBool?, CTy.isPtr, Sem.ofIntCast, CTy.unqual]
  exact hk

theorem gzd_vcBinary_ptr_eq0 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t : CTy} {b : BlockId} {o : Int64}
    {K : Val → CTy → Prop} (hk : K (.int .i32 0) (.int .i32)) :
    vcBinary cfg tags m .eq (.ptr b o) (.ptr t) (Sem.ofIntCast .i32 0) (.int .i32) K := by
  simp [vcBinary, vcPtrEqBool?, CTy.isPtr, Sem.ofIntCast, CTy.unqual]
  exact hk

abbrev gzdDataStr : String := "compressed data error"

/-- `gz_error(state, Z_DATA_ERROR, strm->msg == NULL ? "compressed data error" : strm->msg); break;` as the tail
of the `Z_DATA_ERROR` block, against the block continuation `K` (`Q` after the call). -/
theorem gzd_dataErrCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 : CallContract} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState} {msgv : Val}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hmsg : readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" "msg" = some msgv)
    (hmv : msgv = .null ∨ ∃ mb, msgv = .ptr mb 0)
    (HE0 : msgv = .null → GzdErrCall c2 m os gz 3 gzdDataStr fun m'' os'' =>
      K.normal { regs := gzrDecompRegs gz had ret, stack := [], mem := m'', os := os'' })
    (HE1 : ∀ mb, msgv = .ptr mb 0 → c2.pre m os [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] ∧
      ∀ rv m'' os'', c2.post m os [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] rv m'' os'' →
        K.normal { regs := gzrDecompRegs gz had ret, stack := [], mem := m'', os := os'' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os }
      (.expr ((CExpr.var "gz_error").call [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 3)).paren,
        (CExpr.binary BinOp.eq ((CExpr.var "strm").arrow "msg") (CExpr.lit 0)).cond
          (CExpr.strLit gzdDataStr) ((CExpr.var "strm").arrow "msg")])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  rw [vcExprR_cond_mk]
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "msg") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := gzdZ) (v := msgv) (zStreamLayoutOK_of_init h) rfl (hrf := hmsg) (hk := ?_)
  rw [vcExprR_lit_mk]
  rcases hmv with rfl | ⟨mb, rfl⟩
  · refine gzd_vcBinary_null_eq0 ?_
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hpt2, hva2]; erw [gzd_coerce_m3]
    dsimp only
    obtain ⟨hp2, hk2⟩ := HE0 rfl (by decide) sb hle base
    exact ⟨hp2, fun rv2 m'' os'' hpo2 => hk2 rv2 m'' os'' hpo2⟩
  · refine gzd_vcBinary_ptr_eq0 ?_
    refine vcBranch_int_eq_zero rfl ?_
    refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "msg") (stTag := "z_stream_s")
      (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
      (b := gz) (off := gzdZ) (v := .ptr mb 0) (s := { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os })
      (zStreamLayoutOK_of_init h) rfl (hrf := hmsg) (hk := ?_)
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hpt2, hva2]; erw [gzd_coerce_m3]
    dsimp only
    obtain ⟨hp2, hk2⟩ := HE1 mb rfl
    exact ⟨hp2, fun rv2 m'' os'' hpo2 => hk2 rv2 m'' os'' hpo2⟩

end Zlib.Proof.GzreadDc

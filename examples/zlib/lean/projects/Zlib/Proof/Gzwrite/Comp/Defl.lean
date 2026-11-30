import Zlib.Proof.Gzwrite.Comp.Loop
import Zlib.Proof.Deflate.Main.Spec

/-! # `gz_comp`, segment 6: the `deflate` step of the compressed loop (`Zlib.Proof.GzwriteCompDefl`)

```
have = strm->avail_out;
ret = deflate(strm, flush);
if (ret == Z_STREAM_ERROR) { gz_error(...); return -1; }
have -= strm->avail_out;
```
against `GzwDeflatePostW`; the `Z_STREAM_ERROR` block is a continuation hypothesis. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_sub_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {t2 : CTy} (ht2 : t2.intKind? = some .u32) {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht2]; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

theorem coerceCallArgs_deflate_w {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {gEnv : Env} {m0 m : Mem}
    {os0 : OSState}
    (D : FrozenCallSpec prog cfg ext Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0)) (gz : BlockId) (flush : BitVec 32)
    (t1 t2 : CTy) :
    Sem.coerceCallArgs m D.spec.paramTys D.spec.variadic
      [(.ptr gz 136, t1), (.int .i32 flush, t2)] = some [.ptr gz 136, .int .i32 flush] := by
  rw [D.paramTys_eq, D.variadic_eq]
  simp [Zlib.Deflate.deflateTU_fn_deflate, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
    Sem.ofIntCast, IntKind.signed, guard]
  show Val.int IntKind.i32 (BitVec.ofInt 32 flush.toInt) = Val.int IntKind.i32 flush
  rw [BitVec.ofInt_toInt]

/-- The statements of the compressed-loop body block. -/
def gzCompIterList (cfg : AnnConfig) : List AnnStmt :=
  match gzCompIterBody cfg with
  | .block l => l
  | _ => []

/-- The `Z_STREAM_ERROR` block. -/
def gzCompErrBlock (cfg : AnnConfig) : AnnStmt :=
  match (gzCompIterList cfg).drop 3 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzComp_defl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "deflate" = some D.spec.toCallContract)
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState} {put hv writ ret : Val} {ao : Nat}
    (hst : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty)
    (hao : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao)
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr gz 136, .int .i32 flush])
    (Hpost : ∀ rv m' os', GzwDeflPostX prog gEnv m0 os0 m os [.ptr gz 136, .int .i32 flush] rv m' os' →
      ∃ r : BitVec 32, rv = .int .i32 r ∧
        (r = BitVec.ofInt 32 (-2) → ∀ kk : ContPost, kk.onReturn = K.onReturn →
          vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
            { regs := (gzCompRegsV gz flush put (Sem.ofIntCast .u32 (valIntNum .u32 (BitVec.ofNat 32 ao)))
                writ (Sem.ofIntCast .i32 (valIntNum .i32 r))), stack := [], mem := m', os := os' }
            (gzCompErrBlock cfg)) ∧
        (r ≠ BitVec.ofInt 32 (-2) → StructAt prog.tags m' gz 136 zStreamSchema true FieldVals.empty ∧
          ∃ ao', readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧
            K.normal { regs := (gzCompRegsV gz flush put (.int .u32 (BitVec.ofNat 32 ao - BitVec.ofNat 32 ao'))
              writ (.int .i32 r)), stack := [], mem := m', os := os' })) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsV gz flush put hv writ ret, stack := [], mem := m, os := os } ((gzCompIterList cfg).drop 1) := by
  have hok_z := zStreamLayoutOK_of_init h
  have hst1 := hst.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
    (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hao).2
  unfold gzCompErrBlock at Hpost
  unfold gzCompIterList gzCompIterBody gzCompBodyList at Hpost ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at Hpost ⊢
  simp only [List.drop, hjoins, hgl, hl1] at Hpost ⊢
  -- have = strm->avail_out;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcDiscardAssignVarCont_some]
  refine sh_vcExprR_arrow hst1 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
  refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
  subst hbv
  try dsimp only
  -- ret = deflate(strm, flush);
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflate ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨D.sym_eq, D.retTy_eq.symm, by rw [D.paramTys_eq], D.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  rw [List.singleton_append, coerceCallArgs_deflate_w D gz flush]
  dsimp only
  rw [D.pre_eq]
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  rw [D.post_eq] at hpo
  obtain ⟨r, rfl, Herr, Hok⟩ := Hpost rv m' os' hpo
  rw [D.retTy_eq]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
  refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
  subst hbv
  try dsimp only
  -- if (ret == Z_STREAM_ERROR) ...
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_paren_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, CTy.decay]
  refine vcBinary_i32_eq (a := BitVec.ofInt IntKind.i32.bits r.toInt) (b := BitVec.ofInt IntKind.i32.bits (-2)) ?_
  by_cases hr : r = BitVec.ofInt 32 (-2)
  · subst hr
    simp only [↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    exact Herr rfl _ rfl
  · have hne : decide ((BitVec.ofInt 32 r.toInt).toInt = (BitVec.ofInt 32 (-2)).toInt) = false := by
      simp only [decide_eq_false_iff_not, BitVec.ofInt_toInt]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    obtain ⟨hst', ao', hao', Hk⟩ := Hok hr
    have hst1' := hst'.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
      (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hao').2
    -- have -= strm->avail_out;
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some]
    refine sh_vcExprR_arrow hst1' rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set, Sem.ofIntCast, valIntNum, IntKind.signed]
    refine ⟨rfl, Val.noConfusion, ?_⟩
    simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine vcBinary_u32_sub_w rfl ?_
    refine vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩
    subst hbv
    try dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte]
    have e1 : ∀ x : BitVec 32, (BitVec.ofInt IntKind.u32.bits (if false = true then x.toInt else ↑x.toNat) : BitVec 32) = x := by
      intro x; simp; try rfl
    have e2 : ∀ x : BitVec 32, (BitVec.ofInt IntKind.i32.bits x.toInt : BitVec 32) = x := fun x => BitVec.ofInt_toInt
    erw [e1, e2]
    exact Hk

end Zlib.Proof

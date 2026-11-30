import Zlib.Proof.Gzwrite.Comp.VC2
import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # `gz_comp`, segment 4: the `reset` handling and `ret = Z_OK` (`Zlib.Proof.GzwriteCompVC4`)

```
if (state->reset) {
  if (strm->avail_in == 0 && flush == Z_NO_FLUSH) return 0;
  deflateReset(strm);
  state->reset = 0;
}
ret = Z_OK;
```
-/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_u32_eq0_val {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a : Nat} (ha : (BitVec.ofNat 32 a).toNat = a) {t1 : CTy} (ht1 : t1.intKind? = some .u32)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (if decide (a = 0) = true then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 a)) t1 (Sem.ofIntCast .i32 0) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, ha,
    show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 32 0).toNat = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases hc : a = 0
  · subst hc; simpa [Sem.cmpOrd] using hk
  · have hne_i : ((a : Int) == ((0 : Nat) : Int)) = false := beq_false_of_ne (by omega)
    simpa [Sem.cmpOrd, hne_i, hc] using hk

abbrev gzCompRegsRet (gz : BlockId) (flush : BitVec 32) : RegEnv :=
  (gzCompRegs gz flush).set "ret" (.int .i32 0) (.int .i32)

theorem gzComp_reset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "deflateReset" = some R.spec.toCallContract)
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    {vals : FieldVals} {rr : BitVec IntKind.i32.bits} {a : Nat}
    (hsat : StructAt prog.tags mm gz 0 gzStateSchema true vals) (hvr : vals "reset" = some (.int .i32 rr))
    (hst : StructAt prog.tags mm gz 136 zStreamSchema true FieldVals.empty)
    (hav : readNatField? prog.tags mm (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (Hret0 : rr ≠ 0 → a = 0 → flush = 0 → K.onReturn (.int .i32 0) mm osm)
    (HR : rr ≠ 0 → ¬ (a = 0 ∧ flush = 0) →
      DeflateResetPre prog gEnv m0 os0 mm osm [.ptr gz 136] ∧
      ∀ rv m1 os1, FrozenDeflateResetPost prog gEnv m0 os0 mm osm [.ptr gz 136] rv m1 os1 →
        StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty ∧
        ∀ m2, MemMutRange m1 m2 gz 104 108 →
          readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 0 →
          vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
            { regs := gzCompRegsRet gz flush, stack := [], mem := m2, os := os1 } ((gzCompBodyList cfg).drop 7))
    (HN : rr = 0 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzCompRegsRet gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 7)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegs gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 5) := by
  have hok_z := zStreamLayoutOK_of_init h
  have hst1 := hst.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hav_nat : (BitVec.ofNat 32 a).toNat = a := Nat.mod_eq_of_lt hav_lt
  -- the tail `ret = Z_OK; ...` as a function of the state
  have hretK : ∀ (m' : Mem) (os' : OSState),
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzCompRegsRet gz flush, stack := [], mem := m', os := os' } ((gzCompBodyList cfg).drop 7) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzCompRegs gz flush, stack := [], mem := m', os := os' } ((gzCompBodyList cfg).drop 6) := by
    intro m' os' H
    unfold gzCompBodyList at H ⊢
    dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
    simp only [List.drop, hjoins] at H ⊢
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegs]
    rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    exact H
  unfold gzCompBodyList at HR HN ⊢
  unfold gzCompBodyList at hretK
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HR HN hretK ⊢
  simp only [List.drop, hjoins] at HR HN hretK ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _)
    (by decide) (fun _ hp => by cases hp) hvr ?_
  by_cases hr : rr = 0
  · subst hr; exact vcBranch_int_eq_zero rfl (hretK mm osm (HN rfl))
  refine vcBranch_int_ne_zero hr ?_
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := decide (a = 0)) (Q := decide (flush.toInt = (BitVec.ofInt 32 0).toInt)) ?_ ?_ ?_ ?_
  · rw [vcExprR_binary_mk]
    refine sh_vcExprR_arrow hst1 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_u32_eq0_val hav_nat rfl ⟨rfl, rfl⟩
  · intro _
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegs]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    exact vcBinary_i32_eq (a := (flush : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits 0) ⟨rfl, rfl⟩
  · intro hP hQ
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    have ha0 : a = 0 := of_decide_eq_true hP
    have hf0 : flush = 0 := BitVec.eq_of_toInt_eq (of_decide_eq_true hQ)
    exact Hret0 hr ha0 hf0
  · intro hPQ
    have hnot : ¬ (a = 0 ∧ flush = 0) := fun ⟨h1, h2⟩ => by
      rcases hPQ with h | h
      · simp [h1] at h
      · subst h2; simp at h
    obtain ⟨Hpre, Hpost⟩ := HR hr hnot
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateReset ?_
    dsimp only [CTy.unqual, fnDefSig]
    rw [hctr]
    dsimp only [CallSpec.toCallContract]
    refine ⟨R.sym_eq, R.retTy_eq.symm, by rw [R.paramTys_eq], R.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegs]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : ∀ t : CTy, Sem.coerceCallArgs mm R.spec.paramTys R.spec.variadic [(.ptr gz 136, t)] = some [.ptr gz 136] := by
      intro t
      rw [R.paramTys_eq, R.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gz, 136, rfl⟩)
    rw [hco]
    dsimp only
    rw [R.pre_eq]
    refine ⟨Hpre, fun rv m1 os1 hpo => ?_⟩
    rw [R.post_eq] at hpo
    obtain ⟨hsat1, Hk⟩ := Hpost rv m1 os1 hpo
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _)
      (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat1 (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
    have hr2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 0 :=
      hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
    try dsimp only
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact hretK m2 os1 (Hk m2 hmut2 hr2)

end Zlib.Proof

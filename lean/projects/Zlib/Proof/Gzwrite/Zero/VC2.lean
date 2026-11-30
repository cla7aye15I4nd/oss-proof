import Zlib.Proof.Gzwrite.Zero.VC1
import Zlib.Proof.Gzwrite.Preds
import Zlib.Proof.Gzwrite.Zero.Preds
import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # `gz_zero`, segment 3: `if (strm->avail_in && gz_comp(state, Z_NO_FLUSH) == -1) return -1;`
(`Zlib.Proof.GzwriteZeroVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_comp_w {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {gEnv : Env} {m0 m : Mem}
    {os0 : OSState}
    (C : FrozenCallSpec prog cfg ext gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) (gzBid : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gzBid 0, stateTy), (Sem.ofIntCast .i32 0, .int .i32)] = some [.ptr gzBid 0, .int .i32 0] := by
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [gzwriteTU_fn_gz_comp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzZero_compTest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (cfg : AnnConfig) (hjoins : ∀ i, cfg.joins i = none)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some C.spec.toCallContract)
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {a : Nat}
    (hst : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty)
    (hav : readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (hpreC : a ≠ 0 → GzCompPre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0])
    (Hret : a ≠ 0 → ∀ rv m1 os1, GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] rv m1 os1 →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) → k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1)
    (Hmain : ∀ m1 os1, ((a = 0 ∧ m1 = m ∧ os1 = os) ∨
        (a ≠ 0 ∧ ∃ rv, GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
        { regs := gzZeroRegs gz, stack := [], mem := m1, os := os1 } ((gzZeroBodyList cfg).drop 5)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
      { regs := gzZeroRegs gz, stack := [], mem := m, os := os } ((gzZeroBodyList cfg).drop 4) := by
  have hok_z := zStreamLayoutOK_of_init h
  have hst1 := hst.withField (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hbv : (BitVec.ofNat IntKind.u32.bits a = 0) ↔ a = 0 := by
    constructor
    · intro he
      have h1 := congrArg BitVec.toNat he
      have h2 : a % 2 ^ IntKind.u32.bits = a := Nat.mod_eq_of_lt hav_lt
      simp only [BitVec.toNat_ofNat] at h1
      rw [h2] at h1; exact h1.trans rfl
    · intro he; subst he; rfl
  unfold gzZeroBodyList at Hmain ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at Hmain ⊢
  simp only [List.drop, hjoins] at Hmain ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  refine sh_vcExprR_arrow hst1 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha : a = 0
  · refine vcBranch_int_eq_zero (hbv.mpr ha) ?_
    exact vcBranch_int_eq_zero rfl (Hmain m os (Or.inl ⟨ha, rfl, rfl⟩))
  refine vcBranch_int_ne_zero (fun he => ha (hbv.mp he)) ?_
  rw [vcExprR_binary_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨C.sym_eq, C.retTy_eq.symm, by rw [C.paramTys_eq], C.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegs]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_comp_w C gz]
  dsimp only
  rw [C.pre_eq]
  refine ⟨hpreC ha, fun rv m1 os1 hpo => ?_⟩
  rw [C.post_eq] at hpo
  obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
    obtain ⟨⟨⟨⟨_, _, r, _, _, hrv, _⟩, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
  subst hrv
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [C.retTy_eq]
  refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
  by_cases hr : r = BitVec.ofInt 32 (-1)
  · subst hr
    simp only [decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    refine vcReturn_int rfl ?_
    dsimp only [gzwKBlk, SymState.exitFn, freeStack_nil]
    exact Hret ha _ m1 os1 hpo rfl
  · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
      simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    exact Hmain m1 os1 (Or.inr ⟨ha, _, hpo, fun he => hr (by cases he; rfl)⟩)

end Zlib.Proof

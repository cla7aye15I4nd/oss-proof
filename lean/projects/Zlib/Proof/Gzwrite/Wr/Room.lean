import Zlib.Proof.Gzwrite.Wr.Init
import Zlib.Proof.Gzwrite.Api.Write3

/-! # `gz_write`, segment 5: `room = GZ_OFF_MAX - state->x.pos; if (… (z_size_t)room < len) { gz_error; return 0; }`
(`Zlib.Proof.GzwriteWrRoom`)

`x.pos ≥ 0` (write branch of `GzStateInvBase`), so `room ∈ [0, 2^63 - 1]`: the subtraction does not overflow, the
round-trip cast test is true, and the `room < len` exit runs `gz_error(state, Z_DATA_ERROR, "position overflow")`
(`gzwa_errLit_step`) and returns 0.  Continuation `GzwwRest6Hyp`: the `if (len < state->size)` statement and
`return put`, from the step `m → m2` with `len ≤ GZ_OFF_MAX - x.pos`. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- Unsigned 64-bit comparison (operand types any `u64` typedefs). -/
theorem gzww_vcBinary_u64_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {t1 t2 : CTy} (ht1 : t1.intKind? = some .u64) (ht2 : t2.intKind? = some .u64) {a b : BitVec 64}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd op (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .u64 a) t1 (.int .u64 b) t2 K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold vcIntBinOp; dsimp only [valIntNum, Sem.ofIntCast]; rw [hua]
     simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
       BitVec.ofNat_toNat, BitVec.setWidth_eq]
     exact ⟨trivial, hk⟩)

theorem gzww_vcCast_i64_u64 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .u64) {r : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .u64 r) ty) : vcCast m ty (.int .i64 r) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte,
    BitVec.ofInt_toInt] using hk)

theorem gzww_vcCast_u64_i64 {m : Mem} {ty : CTy} (hty : ty.unqual = .int .i64) {r : BitVec 64}
    {K : Val → CTy → Prop} (hk : K (.int .i64 r) ty) : vcCast m ty (.int .u64 r) K :=
  vcCast_int hty (by simpa only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true,
    ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hk)

def gzwwRest6 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body with
  | .block ss => ss.drop 8
  | _ => []

/-- Continuation after the `room` test. -/
def GzwwRest6Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (k : ContPost)
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness) (xPos : Int) (roomV : Val),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    (∃ s, readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s) →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
    0 ≤ xPos → (len.toNat : Int) ≤ 2 ^ 63 - 1 - xPos →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn → GzwwTight prog.tags m2 gw.gzBid →
    (GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m2 gw.gzBid) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len roomV .undef,
        stack := [], mem := m2, os := os2 } (gzwwRest6 L)

theorem gzww_rest5_of6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (L : Nat → Option LoopAnn) (H6 : GzwwRest6Hyp prog gEnv m0 os0 contracts L) :
    GzwwRest5Hyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len k m2 os2 gw2 hpre hlen hstep F2 hsz2 hsk2 hk htight2 hR2
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have F0 := F2
  obtain ⟨⟨hlib2, _, _, hb2, _, hinv2, hmode2, hfresh2, _, hsv2, _, _, _, _, hms2⟩, _⟩ := F0
  have hstep2 : GzWriteStepPre prog gEnv m0 os0 m2 os2 gw2 := ⟨hlib2, hinv2, hmode2, hfresh2, hsv2, hms2⟩
  have hinv2' := hinv2
  rcases hinv2' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    f1, _, _, _, _, _, _, _, _, _, _, f12, f13, _, _, _, _, _, _, _, _, _, hxpos, _⟩
  rw [hb2] at hgz_blk hpath_f f1 f12 f13
  rw [hb2] at hmode2
  have hm : mode = 31153 := by rw [hmode2] at f1; cases f1; rfl
  have hx0 : 0 ≤ xPos := hxpos hm
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsx : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member hsat hok_x : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only [gzwwRest5, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  -- room = GZ_OFF_MAX - state->x.pos;
  rw [vcStmtListGen_cons_mk]
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk]
  refine vcExprR_gz_off_max ?_
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  have hmax_i : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 := by decide
  refine vcBinary_i64_sub rfl rfl (by unfold IntKind.inRange IntKind.minVal IntKind.maxVal; rw [hmax_i, hpi]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega) ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_i64 rfl ⟨vst_int _, vcBindVal_i64 fun r hr => ?_⟩⟩
  have hr_i : r.toInt = 2 ^ 63 - 1 - xPos := by
    rw [hr, BitVec.toInt_sub, hmax_i, hpi]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hr_n : (r.toNat : Int) = 2 ^ 63 - 1 - xPos := by
    have hc := BitVec.toInt_eq_toNat_cond r
    have hlt := r.isLt
    split at hc <;> omega
  dsimp only [RegEnv.set, String.reduceBEq, ↓reduceIte, Bool.false_eq_true]
  -- if ((z_off64_t)(z_size_t)room == room && (z_size_t)room < len) { gz_error(...); return 0; }
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_none (P := true) (Q := decide (r.toNat < len.toNat)) ?_ (fun _ => ?_) (fun _ hq => ?_)
    (fun hpq => ?_)
  · rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_cast_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine gzww_vcCast_i64_u64 rfl ?_
    refine gzww_vcCast_u64_i64 rfl ?_
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine vcBinary_i64_cmp (Or.inl rfl) rfl rfl ?_
    simp only [Sem.cmpOrd, beq_self_eq_true, decide_true, ↓reduceIte, and_self]
  · rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine gzww_vcCast_i64_u64 rfl ?_
    rw [vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine gzww_vcBinary_u64_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_
    simp only [Sem.cmpOrd]
    by_cases hc : r.toNat < len.toNat
    · simp only [hc, decide_true, ↓reduceIte, show ((r.toNat : Int) < (len.toNat : Int)) by omega, and_self]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, show ¬ ((r.toNat : Int) < (len.toNat : Int)) by omega,
        and_self]
  · -- gz_error(state, Z_DATA_ERROR, "position overflow"); return 0;
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    (try dsimp only [CTy.unqual]); rw [hlu_e]
    refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
      by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk]
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
    unfold vcStrLit
    refine ⟨by decide, fun sb hle base => ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [← hb2, gzwa_coerce_gz_error h userExt gw2.gzBid sb]
    dsimp only
    rw [(gz_errorCoreSpec h userExt).pre_eq]
    obtain ⟨Hpre, Hpost⟩ := gzwa_errLit_step h hstep2 (ev := BitVec.ofInt 32 (-3)) (by decide) (by decide)
      "position overflow" (by decide) (by decide) sb hle base
    refine ⟨Hpre, fun rv m4 os4 hpo => ?_⟩
    rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
    obtain ⟨hos4, nm, F4, _, hR4⟩ := Hpost rv m4 os4 hpo
    subst os4
    have Ff := gzw_frozenStepPost_trans F2 F4
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil, List.map]
    rw [hk]
    try rw [hfs]
    exact gzww_post_of_step (r := 0) hstep Ff (Nat.zero_le _) (fun hr => by
      have := hR4 (by rw [hb2]; exact hR2 hr); rw [hb2] at this; exact this)
  · have hle : len.toNat ≤ r.toNat := by
      rcases hpq with hf | hf
      · cases hf
      · have := of_decide_eq_false hf; omega
    exact H6 m os gw bufPtr len k m2 os2 gw2 xPos _ hpre hlen hstep F2 hsz2 hsk2 f13
      hx0 (by omega) hk htight2 hR2

end Zlib.Proof.GzwriteWr

import Zlib.Proof.Gzread.Fetch.Copy1
import Zlib.Proof.Gzread.Look.VC.VC20
import Zlib.Proof.Gzread.Fetch.Look1

/-! # `gz_fetch`, `GZIP` arm VC: `room = gz_room(…); strm->avail_out = room ? room : 1;
strm->next_out = state->out; if (gz_decomp(state) == -1) return -1; break;` (`Zlib.Proof.GzreadFetchGzip1`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_decomp {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_decomp.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_decomp, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

theorem gzr_fetch_gzipArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {cr cd : CallContract} {K : ContPost} {gz ob : BlockId} {room : Val} {m1 : Mem} {os1 : OSState}
    {vals zvals : FieldVals} {w : BitVec 32}
    (hcr : contracts "gz_room" = some cr) (hsymr : cr.sym = "gz_room") (hretr : cr.retTy = .int .u32)
    (hptr : cr.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hvar : cr.variadic = false)
    (hcd : contracts "gz_decomp" = some cd) (hsymd : cd.sym = "gz_decomp") (hretd : cd.retTy = .int .i32)
    (hptd : cd.paramTys = gzreadTU_fn_gz_decomp.params.map (·.ty)) (hvad : cd.variadic = false)
    (hsat : StructAt prog.tags m1 gz 0 gzStateSchema true vals) (hvs : vals "size" = some (.int .u32 w))
    (hvo : vals "out" = some (.ptr ob 0))
    (hz : StructAt prog.tags m1 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true zvals)
    (Hpre : cr.pre m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))])
    (H : ∀ rv m2 os2, cr.post m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))] rv m2 os2 →
      ∃ rr : BitVec 32, rv = .int .u32 rr ∧ (∀ b, m2.blocks b = m1.blocks b) ∧
        ∀ m3, StructAt prog.tags m3 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
            (zvals.set "avail_out" (.int .u32 (gzrRoomLen rr))) →
          MemMutRange m2 m3 gz 168 172 →
          ∀ m4, StructAt prog.tags m4 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
              ((zvals.set "avail_out" (.int .u32 (gzrRoomLen rr))).set "next_out" (.ptr ob 0)) →
            MemMutRange m3 m4 gz 160 168 →
            cd.pre m4 os2 [.ptr gz 0] ∧
            ∀ rv' m5 os5, cd.post m4 os2 [.ptr gz 0] rv' m5 os5 →
              ∃ rd : BitVec 32, rv' = .int .i32 rd ∧
                (rd.toInt = -1 → K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m5 os5) ∧
                (rd.toInt ≠ -1 → K.onBreak { regs := gzrFetchRegs gz (.int .u32 rr), stack := [], mem := m5, os := os5 })) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 }
      (.block (.nop :: (gzrFetchCaseList inv meas).drop 10)) := by
  rw [vcStmtGen_block_cons_mk]
  dsimp only [gzrFetchCaseList, gzrFetchSwitchBody, gzrFetchLoopBody, gzrFetchBodyList, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, gzrFetchCfg, gzreadTU_fn_gz_fetch]
  simp only [↓reduceIte, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  dsimp only
  refine gzr_fetch_roomCall h hcr hsymr hretr hptr hvar hsat hvs Hpre (fun rv m2 os2 hpo => ?_)
  obtain ⟨rr, rfl, hbl, HK⟩ := H rv m2 os2 hpo
  refine ⟨rr, rfl, ?_⟩
  have hsat2 := hsat.of_blocks_eq (hbl gz)
  have hz2 := hz.of_blocks_eq (hbl gz)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
    rfl rfl (by decide) ?_
  rw [vcExprR_cond_mk]
  unfold vcExprR; try dsimp only [gzrFetchRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  by_cases hz0 : rr = 0
  refine vcBranch_int_eq_zero hz0 ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m2, os := os2 }) hz2
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m3 _ hz3 hmm3 => ?_⟩
  rotate_left
  refine vcBranch_int_ne_zero hz0 ?_
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m2, os := os2 }) hz2
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_u32 ⟨vst_int _, fun m3 _ hz3 hmm3 => ?_⟩
  all_goals
    have hz3' : StructAt prog.tags m3 gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) zStreamSchema true
        (zvals.set "avail_out" (.int .u32 (gzrRoomLen rr))) := by
      first | (rw [gzrRoomLen_ne hz0]; exact hz3) | (rw [hz0]; exact hz3)
    have hmm3' : MemMutRange m2 m3 gz 168 172 := hmm3
    have HK' := HK m3 hz3' hmm3'
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
      rfl rfl (by decide) ?_
    have hsat3 := hsat2.of_memMut_field hmm3' (fld := "strm") (by gz_schema_field_tac) (by decide) (by decide)
    have hvo3 : (vals.clear "strm") "out" = some (.ptr ob 0) := by simp [FieldVals.clear, hvo]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat3 (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (by decide) (fun _ hp => by cases hp) hvo3 ?_
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m3, os := os2 }) hz3'
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], fun m4 _ hz4 hmm4 => ?_⟩
    obtain ⟨hpreD, HD⟩ := HK' m4 hz4 hmm4
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    unfold vcExprR; unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_decomp ?_
    simp only [CTy.unqual]; rw [hcd]
    refine ⟨hsymd, hretd.symm, by rw [hptd], hvad.symm, ?_⟩
    rw [vcCallArgs_cons_mk]
    unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hptd, hvad]
    erw [coerceCallArgs_gz_decomp]
    dsimp only
    refine ⟨hpreD, fun rv' m5 os5 hpo => ?_⟩
    obtain ⟨rd, rfl, HM1, HM0⟩ := HD rv' m5 os5 hpo
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hretd]
    refine vcBinary_i32_eq (a' := rd) (ha := ⟨rfl⟩) ?_
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    by_cases hr : rd.toInt = -1
    · have hr' : rd = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (hr.trans (by decide))
      subst hr'
      refine vcBranch_int_ne_zero (by simp; decide) ?_
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      exact HM1 hr
    · refine vcBranch_int_eq_zero (by
        split
        · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
        · rfl) ?_
      try dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      exact HM0 hr

end Zlib.Proof.Gzread

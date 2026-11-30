import Zlib.Proof.Gzread.Fetch.Room
import Zlib.Proof.Gzread.Avail.VC10
import Zlib.Proof.Gzread.Look.VC.VC21

/-! # `gz_fetch`, `COPY` arm VC: `room = gz_room(…); state->x.next = state->out;
if (gz_load(state, state->out, room ? room : 1, &(state->x.have)) == -1) return -1; return 0;`
(`Zlib.Proof.GzreadFetchCopy1`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_load_one {m : Mem} (gz bb hb : BlockId) (bo hoff : Int64) {t1 t2 t4 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_load.params.map (·.ty)) false
      [(.ptr gz 0, t1), (.ptr bb bo, t2), (.int .i32 (BitVec.ofInt IntKind.i32.bits 1), .int .i32), (.ptr hb hoff, t4)] =
      some [.ptr gz 0, .ptr bb bo, .int .u32 1, .ptr hb hoff] := by
  simp [gzreadTU_fn_gz_load, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  decide

/-- The `gz_load` length `room ? room : 1`. -/
def gzrRoomLen (rr : BitVec 32) : BitVec 32 := if rr = 0 then 1 else rr

theorem gzrRoomLen_ne {rr : BitVec 32} (hz : ¬ rr = 0) : gzrRoomLen rr = rr := by
  unfold gzrRoomLen; split
  · rename_i h0; exact absurd h0 hz
  · rfl

theorem gzr_fetch_copyArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {cr cl : CallContract} {K : ContPost} {gz ob : BlockId} {room : Val} {m1 : Mem} {os1 : OSState}
    {vals fvals : FieldVals} {w : BitVec 32}
    (hcr : contracts "gz_room" = some cr) (hsymr : cr.sym = "gz_room") (hretr : cr.retTy = .int .u32)
    (hptr : cr.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hvar : cr.variadic = false)
    (hcl : contracts "gz_load" = some cl) (hsyml : cl.sym = "gz_load") (hretl : cl.retTy = .int .i32)
    (hptl : cl.paramTys = gzreadTU_fn_gz_load.params.map (·.ty)) (hval : cl.variadic = false)
    (hsat : StructAt prog.tags m1 gz 0 gzStateSchema true vals) (hvs : vals "size" = some (.int .u32 w))
    (hvo : vals "out" = some (.ptr ob 0)) (hfs : StructAt prog.tags m1 gz 0 gzFileSchema true fvals)
    (Hpre : cr.pre m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))])
    (H : ∀ rv m2 os2, cr.post m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))] rv m2 os2 →
      ∃ rr : BitVec 32, rv = .int .u32 rr ∧ (∀ b, m2.blocks b = m1.blocks b) ∧
        ∀ m3, StructAt prog.tags m3 gz 0 gzFileSchema true (fvals.set "next" (.ptr ob 0)) →
          MemMutRange m2 m3 gz 8 16 →
          cl.pre m3 os2 [.ptr gz 0, .ptr ob 0, .int .u32 (gzrRoomLen rr), .ptr gz 0] ∧
          ∀ rv' m4 os4, cl.post m3 os2 [.ptr gz 0, .ptr ob 0, .int .u32 (gzrRoomLen rr), .ptr gz 0]
              rv' m4 os4 →
            ∃ rl : BitVec 32, rv' = .int .i32 rl ∧
              (rl.toInt = -1 → K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m4 os4) ∧
              (rl.toInt ≠ -1 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m4 os4)) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 }
      (.block (.nop :: (gzrFetchCaseList inv meas).drop 5)) := by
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
  have hfs2 := hfs.of_blocks_eq (hbl gz)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) rfl ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat2 (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) hvo ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m2, os := os2 }) hfs2
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  rw [vcCast_ptr]
  dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], fun m3 _ hfs3 hmm3 => ?_⟩
  obtain ⟨hpreL, HL⟩ := HK m3 hfs3 hmm3
  try dsimp only
  have hsat3 := hsat2.of_memMut_field hmm3 (fld := "x") (by gz_schema_field_tac) (by decide) (by decide)
  have hvo3 : (vals.clear "x") "out" = some (.ptr ob 0) := by simp [FieldVals.clear, hvo]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_load ?_
  simp only [CTy.unqual]; rw [hcl]
  refine ⟨hsyml, hretl.symm, by rw [hptl], hval.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat3 (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) hvo3 ?_
  rw [vcCallArgs_cons_mk, vcExprR_cond_mk]
  unfold vcExprR; try dsimp only [gzrFetchRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  by_cases hz : rr = 0
  · subst hz
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcExprR_lit_mk]
    rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_member_mk, vcExprL_arrow_mk]
    unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [gzLookStateTy, CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
    dsimp only
    rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]
    dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hptl, hval]
    have e0 : Int64.ofInt ((Int64.ofInt (Int64.toInt 0 + ((0 : Nat) : Int))).toInt + ((0 : Nat) : Int)) = (0 : Int64) := by
      decide
    rw [e0]
    erw [show ofIntCast IntKind.i32 1 = Val.int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl,
      coerceCallArgs_gz_load_one]
    dsimp only
    refine ⟨hpreL, fun rv' m4 os4 hpo => ?_⟩
    obtain ⟨rl, rfl, HM1, HM0⟩ := HL rv' m4 os4 hpo
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hretl]
    refine vcBinary_i32_eq (a' := rl) (ha := ⟨rfl⟩) ?_
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    by_cases hr : rl.toInt = -1
    · have hr' : rl = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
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
      rw [vcStmtListGen_cons_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_i32 ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact HM0 hr
  · refine vcBranch_int_ne_zero hz ?_
    unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_member_mk, vcExprL_arrow_mk]
    unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [gzLookStateTy, CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
    dsimp only
    rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]
    dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hptl, hval]
    have e0 : Int64.ofInt ((Int64.ofInt (Int64.toInt 0 + ((0 : Nat) : Int))).toInt + ((0 : Nat) : Int)) = (0 : Int64) := by
      decide
    rw [e0]
    erw [coerceCallArgs_gz_load]
    dsimp only
    refine ⟨by rw [gzrRoomLen_ne hz] at hpreL; exact hpreL, fun rv' m4 os4 hpo => ?_⟩
    obtain ⟨rl, rfl, HM1, HM0⟩ := HL rv' m4 os4 (by rw [gzrRoomLen_ne hz]; exact hpo)
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hretl]
    refine vcBinary_i32_eq (a' := rl) (ha := ⟨rfl⟩) ?_
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    by_cases hr : rl.toInt = -1
    · have hr' : rl = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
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
      rw [vcStmtListGen_cons_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_i32 ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact HM0 hr

end Zlib.Proof.Gzread

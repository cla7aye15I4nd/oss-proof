import Zlib.Proof.Gzread.Rd.Skip.Eof2
import Zlib.Proof.Gzread.Load.Post15

/-! # `gz_skip`, `eof` arm VC: `if (how == GZIP && err == Z_OK) gz_error(…); skip = 0; past = 1; break;`
(`Zlib.Proof.GzreadRdSkipEof3`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdEofTail : List AnnStmt :=
  [.expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "skip") (CExpr.lit (Int.ofNat 0))),
    .expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "past") (CExpr.lit (Int.ofNat 1))),
    .breakStmt]

/-- `state->skip = 0; state->past = 1; break;` -/
theorem gzrd_skip_eofTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    {mA : Mem} {osA : OSState} {gwA : GzWitness}
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw mA osA gwA) (hgz : gwA.gzBid = gw.gzBid)
    (HB : ∀ mC, GzrdSkipInv prog gEnv m0 os0 m os gw mC osA gwA →
      readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      K.onBreak { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := mC, os := osA }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := mA, os := osA } gzrdEofTail := by
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := I.1.2.1
  rw [hgz] at hgz_blk hpath_f
  have hsatA := gzState_to_structAt_empty h hgz_blk hpath_f
  -- skip = 0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsatA
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_i64 ⟨vst_int _, fun mB _ hsatB hmutB => ?_⟩
  try dsimp only
  -- past = 1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "past" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsatB
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "past" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun mC _ hsatC hmutC => ?_⟩
  try dsimp only
  -- break
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have heff0 : OSLocalEffect mA mA osA osA (gzrdEofMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.refl_mr mA osA _
  have heffB := OSLocalEffect.step_range_mem heff0 hmutB (Option.isSome_iff_exists.mpr hsatA.blk_some) (.head _)
    (by change 112 ≤ 0 + 112; omega) (by change 0 + 112 + 8 ≤ 120; omega)
  have heffC := OSLocalEffect.step_range_mem heffB hmutC (Option.isSome_iff_exists.mpr hsatB.blk_some)
    (.tail _ (.head _)) (by change 92 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
  have hskipC : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 :=
    hsatC.readIntField?_i64 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
  have hpastC : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "past" = some 1 :=
    hsatC.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
  rw [← hgz] at heffC hskipC hpastC
  have I' := gzrd_skipInv_eofWrites h hst0 I heffC hskipC hpastC
  rw [hgz] at hskipC
  exact HB mC I' hskipC

end Zlib.Proof.GzreadRd

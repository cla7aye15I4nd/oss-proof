import Zlib.Proof.Gzread.Fetch.VC1
import Zlib.Proof.Gzread.Avail.VC3
import Zlib.Proof.Gzread.Look.VC.VC18

/-! # `gz_fetch`: `if (state->err != Z_OK && state->err != Z_BUF_ERROR && !state->again) return -1;`
(`Zlib.Proof.GzreadFetchVC2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_fetch_errCheck {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (H : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } ((gzrFetchBodyList inv meas).drop 3)) :
    GzrFetchRestVC prog strict contracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid := by
  obtain ⟨gwP, hargs, hstep, hhave⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rw [hargs] at H ⊢
  clear hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, again, _, _, _, _, err, _, _,
    _, _, _, _, _, f6, _, _, _, _, f11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6
  have hsat := ((gzState_to_structAt_empty h hgz_blk hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  have hei : (BitVec.ofInt 32 err).toInt = err := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hai : (BitVec.ofInt IntKind.i32.bits again == 0) = decide (again = 0) := by
    by_cases h0 : again = 0
    · subst h0; rfl
    · have hne : BitVec.ofInt 32 again ≠ 0 := fun hz => h0 (by
        have := congrArg BitVec.toInt hz
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
      have hb : (BitVec.ofInt IntKind.i32.bits again == 0) = false := beq_eq_false_iff_ne.mpr hne
      rw [hb]; simp [h0]
  unfold GzrFetchRestVC
  dsimp only [gzrFetchBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrFetchCfg,
    gzreadTU_fn_gz_fetch] at H ⊢
  simp only [↓reduceIte, List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := decide (err ≠ 0) && decide (err ≠ -5)) (Q := decide (again = 0))
    (gzL_pure_logAnd
      (by unfold vcExprR; gz_read h, hsat, "err"; unfold vcExprR; refine vcBinary_i32_ne ?_
          rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact ⟨rfl, rfl⟩)
      (fun _ => by
        unfold vcExprR; gz_read h, hsat, "err"
        refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_ne ?_)
        rw [hei, show (BitVec.ofInt 32 (-5)).toInt = -5 by decide]; exact ⟨rfl, rfl⟩))
    (fun _ => by
      rw [vcExprR_unary_mk]; gz_read h, hsat, "again"
      rw [vcUnary_int_mk]
      refine ⟨trivial, ?_, rfl⟩
      dsimp only [vcUnBody]
      rw [hai])
    (fun _ _ => by
      unfold vcStmtGen
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      exact gzr_fetchPostCoh_entryErr hstep hhave)
    (fun _ => H)

end Zlib.Proof.Gzread

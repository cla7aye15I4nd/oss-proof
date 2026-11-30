import Zlib.Proof.Gzwrite.Api.Setp
import Zlib.Proof.Gzwrite.Api.ZeroIf
import Zlib.Proof.Gzwrite.Api.Flush3

/-! # `gzsetparams` body, segments 2-4 (`Zlib.Proof.GzwriteApiSetp2`)

`GzwaSetpTailHyp` from the narrowed continuation `GzwaSetpTail3Hyp`: the mode / error / `direct` test
(`return Z_STREAM_ERROR`, no effect), `gz_error(state, Z_OK, NULL)` (`gzwa_errOk`), the `level` / `strategy`
test (`return Z_OK` after the step), `if (state->skip && gz_zero(state) == -1) return state->err;`
(`gzwa_zeroIf`).  `GzwaSetpTail3Hyp`: the `if (state->size) { … gz_comp(state, Z_BLOCK) … deflateParams … }`
block, the two stores and `return Z_OK`, from a coherent write step. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `l || r` for pure 0/1-valued operands. -/
theorem gzwa_vcExprR_logOr_pure {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {l r : CExpr} {P Q : Bool}
    (hl : vcExprR prog cfg contracts baseEnv { regs := R, stack := stk, mem := m, os := os } [] [] l
      (fun v _ s1 _ _ => v = .int .i32 (if P then 1 else 0) ∧ s1 = { regs := R, stack := stk, mem := m, os := os }))
    (hr : P = false → vcExprR prog cfg contracts baseEnv { regs := R, stack := stk, mem := m, os := os } [] [] r
      (fun v _ s1 _ _ => v = .int .i32 (if Q then 1 else 0) ∧ s1 = { regs := R, stack := stk, mem := m, os := os })) :
    vcExprR prog cfg contracts baseEnv { regs := R, stack := stk, mem := m, os := os } [] [] (.logOr l r)
      (fun v _ s1 _ _ => v = .int .i32 (if (P || Q) then 1 else 0) ∧
        s1 = { regs := R, stack := stk, mem := m, os := os }) := by
  rw [vcExprR_logOr_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) hl; subst hv; subst hs1
  cases P
  · refine vcBranch_int_eq_zero rfl ?_
    refine vcExprR_mono (fun v2 _ s2 _ _ ⟨hv2, hs2⟩ => ?_) (hr rfl); subst hv2; subst hs2
    cases Q
    · exact vcBranch_int_eq_zero rfl ⟨rfl, rfl⟩
    · exact vcBranch_int_ne_zero (by decide) ⟨rfl, rfl⟩
  · exact vcBranch_int_ne_zero (by decide) ⟨rfl, rfl⟩

private theorem gzwa_i32_toInt2 {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The mode / error condition as a pure expression. -/
theorem gzwa_modeCond_expr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {baseEnv : Env} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gw : GzWitness}
    (hR : R.lookup "state" = some (.ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hinv : GzStateInv prog.tags gEnv m gw) :
    ∃ PQ : Bool,
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := R, stack := stk, mem := m, os := os } [] [] gzwaModeCond
        (fun v _ s1 _ _ => v = .int .i32 (if PQ then 1 else 0) ∧ s1 = { regs := R, stack := stk, mem := m, os := os }) ∧
      (PQ = false → readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 ∧
        (∀ e a, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some e →
          readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "again" = some a → e = 0 ∨ a ≠ 0)) := by
  rcases hinv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, again, _, _, _, _, err, _, _,
    f1, _, _, _, _, f6, _, _, _, _, f11, _, _, b1, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, hev⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11
  obtain ⟨ha1, ha2, hav⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6
  have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
      (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set
        "again" (.int .i32 (BitVec.ofInt 32 again))) :=
    (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
      (by gz_schema_field_tac) hev).withField (by gz_schema_field_tac) hav
  have hei := gzwa_i32_toInt2 he1 he2
  have hai := gzwa_i32_toInt2 ha1 ha2
  rcases b1 with rfl | rfl
  · refine ⟨true || false, gzwa_vcExprR_logOr_pure ?_ (fun hc => by cases hc), fun hc => by cases hc⟩
    unfold vcExprR
    refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
  · refine ⟨false || (decide (err ≠ 0) && decide (again = 0)), gzwa_vcExprR_logOr_pure ?_ (fun _ => ?_), fun hQ => ?_⟩
    · unfold vcExprR
      refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
    · rw [vcExprR_paren_mk, vcExprR_logAnd_mk]
      unfold vcExprR
      refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      unfold vcExprR; refine vcBinary_i32_ne ?_
      dsimp only [IntKind.bits]; rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]
      by_cases he0 : err = 0
      · subst he0; exact vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
      · simp only [he0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        refine vcBranch_int_ne_zero (by decide) ?_
        rw [vcExprR_unary_mk]
        refine vcExprR_arrow_gzState h hR (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
          (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        refine (vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 again) _).mpr ⟨trivial, ?_⟩
        dsimp only [vcUnBody]
        by_cases ha0 : again = 0
        · subst ha0; exact vcBranch_int_ne_zero (by decide) ⟨by simp, rfl⟩
        · have hne : BitVec.ofInt 32 again ≠ 0 := fun hz => ha0 (by
            have := congrArg BitVec.toInt hz; rw [hai] at this; simpa using this)
          split
          · rename_i hz; exact absurd (beq_iff_eq.mp hz) hne
          · exact vcBranch_int_eq_zero rfl ⟨by simp [ha0], rfl⟩
    · refine ⟨f1, fun e a he ha => ?_⟩
      rw [f11] at he; cases he; rw [f6] at ha; cases ha
      by_cases h0 : err = 0
      · exact Or.inl h0
      · exact Or.inr (fun ha0 => by simp [h0, ha0] at hQ)

/-- `return state->err` after a coherent write step meets `GzwaPost` (`gzsetparams` registers). -/
theorem gzwa_setp_ret_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {lv st : BitVec 32} {k : ContPost} {m4 : Mem} {os4 : OSState}
    {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4) (hR : GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzsetparams (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 lv, .int .i32 st]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m4, os := os4 }
      (.returnStmt (some (.arrow (.var "state") "err"))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv4 := F.1.2.2.2.2.2.1
  rcases hinv4 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
    _, _, _, _, _, _, _, _, _, _, f11, _, _, _⟩
  rw [hbid4] at hgz_blk hpath_f f11
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
  rw [vcStmtGen_returnStmt_some_mk]
  gz_read h, hsat, "err"
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  refine ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => ?_⟩⟩
  cases gzWitness_eq_of_inv hb0 hi0 hinv0
  exact ⟨_, F, hR⟩

/-- Statements 9.. of the annotated `gzsetparams` body (the `size` block, the stores, `return Z_OK`). -/
def gzwaSetpTail3 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzsetparams.body with
  | .block ss => ss.drop 9
  | _ => []

/-- Named continuation: the `gzsetparams` tail after the `gz_zero` test, from a coherent write step. -/
def GzwaSetpTail3Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (lv st : BitVec 32) (k : ContPost) (m4 : Mem) (os4 : OSState)
    (gw4 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
    readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 →
    GzwaRest prog.tags m4 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzsetparams (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 lv, .int .i32 st]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m4, os := os4 } gzwaSetpTail3

end Zlib.Proof.GzwriteApi

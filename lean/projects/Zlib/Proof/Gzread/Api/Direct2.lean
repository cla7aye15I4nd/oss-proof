import Zlib.Proof.Gzread.Api.Direct1

/-! # `gzdirect`: the `if (mode == GZ_READ && how == LOOK && x.have == 0)` test and `return state->direct == 1;`
(`Zlib.Proof.GzreadApiDirect2`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzra_vcBranch_ite {c : Prop} [Decidable c] {A B : Prop} (hA : c → A) (hB : ¬ c → B) :
    vcBranch (.int .i32 (if c then (1 : BitVec IntKind.i32.bits) else 0)) A B := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (hA hc)
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hB hc)

theorem gzra_toInt32 {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `return state->direct == 1;` -/
theorem gzra_direct_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {mX : Mem} {osX : OSState} {gz : BlockId} {pv : Val}
    {d : Int} (hblk : HeapRwBlock mX gz 248 8) (hpath : readField? prog.tags mX (.ptr gz 0) "gz_state" "path" = some pv)
    (hd : readIntField? prog.tags mX (.ptr gz 0) "gz_state" "direct" = some d)
    (HK : ∀ r : BitVec 32, K.onReturn (.int .i32 r) mX osX) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzraDirRegs gz, stack := [], mem := mX, os := osX }
      (.returnStmt (some (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "direct") (CExpr.lit (Int.ofNat 1))))) := by
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hd
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) hrv
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact HK _

end Zlib.Proof.GzreadApi

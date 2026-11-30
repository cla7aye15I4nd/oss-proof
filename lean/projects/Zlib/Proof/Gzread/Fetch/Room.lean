import Zlib.Proof.Gzread.Fetch.Arms
import Zlib.Proof.Gzread.Look.VC.VC22
import Zlib.Proof.Gzread.Look.VC.VC9

/-! # `gz_fetch`: `room = gz_room(state, state->size << 1);` (shared by `COPY` and `GZIP`)
(`Zlib.Proof.GzreadFetchRoom`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_fetch_roomCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {gz : BlockId} {room : Val}
    {m1 : Mem} {os1 : OSState} {vals : FieldVals} {w : BitVec 32} {hd2 : AnnStmt} {tl : List AnnStmt}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (hsat : StructAt prog.tags m1 gz 0 gzStateSchema true vals) (hvs : vals "size" = some (.int .u32 w))
    (Hpre : c.pre m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))])
    (H : ∀ rv m2 os2, c.post m1 os1 [.ptr gz 0, .int .u32 (w <<< (1 : Nat))] rv m2 os2 →
      ∃ rr : BitVec 32, rv = .int .u32 rr ∧
        vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
          { regs := gzrFetchRegs gz (.int .u32 rr), stack := [], mem := m2, os := os2 } (hd2 :: tl)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 }
      (.expr (.assign .eq (.var "room") ((CExpr.var "gz_room").call
        [CExpr.var "state", CExpr.binary BinOp.shl ((CExpr.var "state").arrow "size") (CExpr.lit 1)])) :: hd2 :: tl) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrFetchRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_room ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) hvs ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay]
  rw [show Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) from rfl]; erw [gzLook_vcBinary_shl_u32]
  refine ⟨by decide, ?_⟩
  rw [show (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)).toNat = 1 from by decide]
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append]
  rw [hpt, hva]; erw [coerceCallArgs_gz_room]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨rr, rfl, HK⟩ := H rv m' os' hpo
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_u32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact HK

end Zlib.Proof.Gzread

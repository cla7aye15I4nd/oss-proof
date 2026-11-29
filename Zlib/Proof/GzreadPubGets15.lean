import Zlib.Proof.GzreadPubGets14

/-! # `gzgets` loop body, statements 3–4: `n = state->x.have > left ? left : state->x.have;
n = gz_room(state, n);` (`Zlib.Proof.GzreadPubGets15`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_gets_room {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {c : CallContract} {c3 : CallContract}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HCR : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzRoomPre prog gEnv m0 os0 mS osS args →
      c.pre mS osS args ∧ ∀ rv m2 os2, c.post mS osS args rv m2 os2 → GzRoomPostS prog mS osS args rv m2 os2)
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HC : GzrpGSegCHyp prog gEnv m0 os0 strict contracts LA)
    (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh v : Nat) (kb : ContPost)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 v)) j [] mm oss) gw2)
    (hxh : readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh)
    (hv32 : v < 2 ^ 32) (hv1 : 1 ≤ v) (hvx : v ≤ xh) (hvl : v ≤ bv.toInt.toNat - 1 - j)
    (hbud : strict = true → oss.readBudget.isSome = true)
    (KB : GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 v)) j [] mm oss) ((gzrpGBL LA).drop 3) := by
  have HO := gzrp_gets_ovf (LA := LA) h hc3 hsym3 hret3 hpt3 hva3 HC3 HC S0 gz b o bv j eolV
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HO ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HO ⊢
  simp only [List.drop] at HO ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_room ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  done

end Zlib.Proof.GzreadPub

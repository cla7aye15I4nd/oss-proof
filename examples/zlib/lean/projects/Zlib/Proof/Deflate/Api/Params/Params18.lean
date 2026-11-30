import Zlib.Proof.Deflate.Api.Params.Params17

/-!
# `deflateParams` segment 5 (`Zlib.Proof.DeflateApiParams18`): `s->strategy = strategy; return Z_OK;`
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateApi

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

set_option hygiene false in
local macro "shb_eq_step' " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

theorem dap_s8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {fnm : String}
    (R : DapR8 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw) :
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      (dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩ (dapStmts.drop 9) := by
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have shb0 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema FieldVals.empty [] :=
    SymHeap1B.init R.sa2
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  rw [vcExprR_var_mk]
  dapi_steps
  first
    | refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    | refine ⟨List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only
  shb_eq_step' shb0 , "strategy"
  dapi_steps
  have hsgI : (BitVec.ofInt 32 st.toInt).toInt = st.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := st))
  have hheap : HeapRwBlock m_cur dw.stBid 5968 8 := by
    obtain ⟨blk, hblk⟩ := shb0.sh.sAt.blk_some
    obtain ⟨blk1, hb1, hk1, hp1, hsz1, hal1⟩ := R.inv1.1.2.1
    obtain ⟨blk0, hb0, hm0, _⟩ := R.eff2.2.2.2.1 dw.stBid blk1 hb1 (Or.inr (Or.inl rfl)) id
    obtain ⟨hmeta, _⟩ := shb0.bytesOut blk0 blk hb0 hblk
    exact ⟨blk, hblk, hmeta.2.2.2.1.trans (hm0.2.2.2.1.trans hk1), hmeta.2.2.1.trans (hm0.2.2.1.trans hp1),
      by rw [hmeta.1, hm0.1]; exact hsz1, by rw [hmeta.2.1, hm0.2.1]; exact hal1⟩
  exact dap_final_post h R
    (fun fld hf => shb0.sh.readField?_unchanged hcomp rfl (by simpa using hf))
    (shb0.sh.sAt.readIntField?_i32 (fld := "strategy") (hf := by deflate_schema_field_tac) (hz := hsgI))
    shb0.sh.eff_block
    (dap_bytes_mid hok_d shb0.bytesOut (fun _ _ => shb0.sh.sAt.blk_some))
    hheap (shb0.sh.libGlobalsOk R.lib2) 0

end Zlib.Proof.DeflateApiParams

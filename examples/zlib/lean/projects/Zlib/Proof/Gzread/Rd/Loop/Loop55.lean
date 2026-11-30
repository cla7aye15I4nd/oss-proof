import Zlib.Proof.Gzread.Rd.Loop.Loop54

/-! # `gz_read` loop, `GZIP` arm: the VC of the five statements (`Zlib.Proof.GzreadRdLoop55`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdDecompList : List AnnStmt :=
  [.expr (CExpr.assign AssignOp.eq (((CExpr.var "state").arrow "strm").member "avail_out") (gzrdV "n")),
    .expr (CExpr.assign AssignOp.eq (((CExpr.var "state").arrow "strm").member "next_out")
      (CExpr.cast (CTy.int IntKind.u8).ptr (gzrdV "buf"))),
    .expr (CExpr.assign AssignOp.eq (gzrdV "err") ((CExpr.var "gz_decomp").call [gzrdV "state"])),
    .expr (CExpr.assign AssignOp.eq (gzrdV "n") gzrdHave),
    .expr (CExpr.assign AssignOp.eq gzrdHave (CExpr.lit (Int.ofNat 0)))]

theorem gzrd_decomp_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cd : CallContract} {K : ContPost} {gz bb bid : BlockId}
    {boffC : Int64} {lenC got : BitVec 64} {mR : Mem} {os1 : OSState} {r : BitVec 32} {zvals : FieldVals}
    (hcd : contracts "gz_decomp" = some cd) (hsym : cd.sym = "gz_decomp") (hret : cd.retTy = .int .i32)
    (hpt : cd.paramTys = gzreadTU_fn_gz_decomp.params.map (·.ty)) (hva : cd.variadic = false)
    (hs : GzrdSlotOK mR bid) (hr : Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r))
    (hz : StructAt prog.tags mR gz 136 zStreamSchema true zvals) (hgzbid : gz ≠ bid)
    (HD : ∀ mS, MemMutRange mR mS gz 160 172 →
      StructAt prog.tags mS gz 136 zStreamSchema true
        ((zvals.set "avail_out" (.int .u32 r)).set "next_out" (.ptr bb boffC)) →
      cd.pre mS os1 [.ptr gz 0] ∧ ∀ rv mD osD, cd.post mS os1 [.ptr gz 0] rv mD osD →
        ∃ (e : BitVec 32) (xh : Nat) (vxD : FieldVals), rv = .int .i32 e ∧ xh < 2 ^ 32 ∧
          StructAt prog.tags mD gz 0 gzFileSchema true vxD ∧ vxD "have" = some (.int .u32 (BitVec.ofNat 32 xh)) ∧
          GzrdSlotOK mD bid ∧
          ∀ mN m3, Sem.writeVal mD bid 0 (.int .u32) (.int .u32 (BitVec.ofNat 32 xh)) = some mN →
            StructAt prog.tags m3 gz 0 gzFileSchema true
              (vxD.set "have" (.int .u32 (BitVec.ofInt 32 (Int.ofNat 0)))) →
            MemMutRange mN m3 gz 0 4 →
            K.normal
              { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 e),
                stack := [("n", bid, .int .u32)], mem := m3, os := osD }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := mR, os := os1 } gzrdDecompList := by
  have hblk : ∃ blk, mR.blocks bid = some blk := let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩
  -- `state->strm.avail_out = n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrd_assign_strm h rfl List.not_mem_nil fieldLayout_z_stream_s_avail_out rfl ?_
  refine gzrd_nRead rfl hblk hr ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := mR, os := os1 }) hz
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_u32 ⟨vst_int _, fun mA _ hzA hmutA => ?_⟩
  change MemMutRange mR mA gz 168 172 at hmutA
  try dsimp only
  -- `state->strm.next_out = (unsigned char *)buf;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrd_assign_strm h rfl List.not_mem_nil fieldLayout_z_stream_s_next_out rfl ?_
  rw [vcExprR_cast_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine vcCast_ptr_ptr ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := mA, os := os1 }) hzA
    (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  rw [vcCast_ptr]
  dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], fun mS _ hzS hmutS => ?_⟩
  change MemMutRange mA mS gz 160 168 at hmutS
  try dsimp only
  have hmutRS : MemMutRange mR mS gz 160 172 := gzL_memMut_trans (lo := 160) (hi := 172) hmutA hmutS
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Hpre, Hpost⟩ := HD mS hmutRS hzS
  have hbidS : mS.blocks bid = mR.blocks bid := hmutRS.2.1 bid (Ne.symm hgzbid)
  -- `err = gz_decomp(state);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_decomp ?_
  simp only [CTy.unqual]; rw [hcd]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzrd_coerceCallArgs_decomp]
  dsimp only
  refine ⟨Hpre, fun rv mD osD hpo => ?_⟩
  obtain ⟨e, xh, vxD, rfl, hxh, hsxD, hvh, hsD, HK⟩ := Hpost rv mD osD hpo
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_i32 ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `n = state->x.have;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrd_nWrite rfl ?_
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsxD (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) hvh ?_
  refine gzrd_nFinish (v := BitVec.ofNat 32 xh) hsD (fun mN hwN => ?_)
  have hgzN : mN.blocks gz = mD.blocks gz := writeVal_blocks_ne hwN hgzbid
  -- `state->x.have = 0;`
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXHaveFd) h rfl List.not_mem_nil gzrd_field_x_have rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := mN, os := osD }) (hsxD.of_blocks_eq hgzN)
    (StructSchema.field?_mem gzrd_field_x_have).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun m3 _ hs3 hmut3 => ?_⟩
  change MemMutRange mN m3 gz 0 4 at hmut3
  exact HK mN m3 hwN hs3 hmut3

end Zlib.Proof.GzreadRd

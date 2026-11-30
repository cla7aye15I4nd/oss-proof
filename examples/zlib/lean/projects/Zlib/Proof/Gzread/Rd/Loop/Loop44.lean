import Zlib.Proof.Gzread.Rd.Loop.Loop43
import Zlib.Proof.Gzread.Look.ResetRel
import Zlib.Proof.Gzread.Look.VC.VC21

/-! # `gz_read` loop, copy arm: `memcpy(buf, state->x.next, n); state->x.next += n; state->x.have -= n;
if (state->err != Z_OK) err = -1;` (VC part) (`Zlib.Proof.GzreadRdLoop44`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_coerceCallArgs_memcpy {m : Mem} (bd ob : BlockId) (od io : Int64) (w : BitVec 32) (t1 t2 t3 : CTy) :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr bd od, t1), (.ptr ob io, t2), (.int .u32 w, t3)] =
      some [.ptr bd od, .ptr ob io, .int .u64 (BitVec.setWidth IntKind.u64.bits w)] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

abbrev gzrdXNextFd : FieldDesc := { name := "next", off := 8, ty := .ptr (.int .u8), sz := 8, align := 8 }
theorem gzrd_field_x_next : gzFileSchema.field? "next" = some gzrdXNextFd := by gz_schema_field_tac
abbrev gzrdXHaveFd : FieldDesc := { name := "have", off := 0, ty := .int .u32, sz := 4, align := 4 }
theorem gzrd_field_x_have : gzFileSchema.field? "have" = some gzrdXHaveFd := by gz_schema_field_tac

abbrev gzrdCopyErrIf : AnnStmt :=
  .ifStmt (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit (Int.ofNat 0)))
    (.expr (CExpr.assign AssignOp.eq (gzrdV "err") (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 1))))) none

theorem gzrd_copy_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm : CallContract} {K : ContPost} {gz bb bid ob : BlockId}
    {boffC : Int64} {lenC got : BitVec 64} {mR1 : Mem} {os1 : OSState} {k : BitVec 32} {xh xOff : Nat}
    {vx : FieldVals} {pv : Val} {errv : Int} {oblk : Block}
    (hcm : contracts "memcpy" = some cm) (hsym : cm.sym = "memcpy") (hret : cm.retTy = .ptr .void)
    (hpt : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hva : cm.variadic = false)
    (hs : GzrdSlotOK mR1 bid) (hk : Sem.readVal prog.tags mR1 bid 0 (.int .u32) = some (.int .u32 k))
    (hsx : StructAt prog.tags mR1 gz 0 gzFileSchema true vx)
    (hvn : vx "next" = some (.ptr ob (Int64.ofNat xOff))) (hvh : vx "have" = some (.int .u32 (BitVec.ofNat 32 xh)))
    (hrw : HeapRwBlock mR1 gz 248 8) (hpath : readField? prog.tags mR1 (.ptr gz 0) "gz_state" "path" = some pv)
    (herr : readIntField? prog.tags mR1 (.ptr gz 0) "gz_state" "err" = some errv) (hne : gz ≠ os1.errnoBlk)
    (hbgz : bb ≠ gz) (hbid : bb ≠ bid) (hbob : bb ≠ ob) (hgzbid : gz ≠ bid)
    (hob : mR1.blocks ob = some oblk) (hxle : xOff + k.toNat ≤ oblk.size)
    (Hpre : cm.pre mR1 os1 [.ptr bb boffC, .ptr ob (Int64.ofNat xOff), .int .u64 (BitVec.setWidth IntKind.u64.bits k)])
    (hpost : ∀ rv m2 os2, cm.post mR1 os1 [.ptr bb boffC, .ptr ob (Int64.ofNat xOff),
      .int .u64 (BitVec.setWidth IntKind.u64.bits k)] rv m2 os2 →
      MemcpyPost mR1 os1 [.ptr bb boffC, .ptr ob (Int64.ofNat xOff), .int .u64 (BitVec.setWidth IntKind.u64.bits k)]
        rv m2 os2)
    (H : ∀ rv mM mN mH (e : BitVec 32),
      MemcpyPost mR1 os1 [.ptr bb boffC, .ptr ob (Int64.ofNat xOff), .int .u64 (BitVec.setWidth IntKind.u64.bits k)]
        rv mM os1 →
      (∀ x, x ≠ bb → mM.blocks x = mR1.blocks x) →
      MemMutRange mM mN gz 8 16 → MemMutRange mN mH gz 0 4 →
      StructAt prog.tags mH gz 0 gzFileSchema true
        ((vx.set "next" (.ptr ob (Int64.ofNat (xOff + k.toNat)))).set "have"
          (.int .u32 (BitVec.ofNat 32 xh - k))) →
      K.normal
        { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 e),
          stack := [("n", bid, .int .u32)], mem := mH, os := os1 }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := mR1, os := os1 }
      [.expr ((CExpr.var "memcpy").call [gzrdV "buf", gzrdNext, gzrdV "n"]),
        .expr (CExpr.assign AssignOp.addEq gzrdNext (gzrdV "n")),
        .expr (CExpr.assign AssignOp.subEq gzrdHave (gzrdV "n")), gzrdCopyErrIf] := by
  have hblk : ∃ blk, mR1.blocks bid = some blk := let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩
  -- memcpy
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
  simp only [CTy.unqual]; rw [hcm]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx gzrd_field_x_next (by decide) (fun _ hp => by cases hp)
    hvn ?_
  rw [vcCallArgs_cons_mk]
  refine gzrd_nRead rfl hblk hk ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [gzrd_coerceCallArgs_memcpy]
  dsimp only
  refine ⟨Hpre, fun rv mM osM hpo => ?_⟩
  have hP := hpost rv mM osM hpo
  have hP' := hP
  obtain ⟨bd, bs, od, os_, n', hargs, _, hos, _, hother, _⟩ := hP'
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _⟩ := hargs
  subst hos
  try dsimp only
  have hgzM : mM.blocks gz = mR1.blocks gz := hother gz (Ne.symm hbgz)
  have hbidM : mM.blocks bid = mR1.blocks bid := hother bid (Ne.symm hbid)
  have hobM : mM.blocks ob = mR1.blocks ob := hother ob (Ne.symm hbob)
  have hsxM := hsx.of_blocks_eq hgzM
  have hkM : Sem.readVal prog.tags mM bid 0 (.int .u32) = some (.int .u32 k) := by
    rw [readVal_eq_of_blocks_eq prog.tags hbidM]; exact hk
  have hblkM : ∃ blk, mM.blocks bid = some blk := by rw [hbidM]; exact hblk
  -- `state->x.next += n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXNextFd) h rfl List.not_mem_nil gzrd_field_x_next rfl ?_
  refine gzrd_nRead rfl hblkM hkM ?_
  refine StructAt.vc_compound_write_match_at (fd := gzrdXNextFd) (off := 0) rfl hsxM gzrd_field_x_next rfl rfl hvn
    (fun _ hp => by cases hp) ?_
  refine vcBinary_ptr_add_u8_u32_gr (by rw [hobM]; exact hob) hxle ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun mN _ hsN hmutN => ?_⟩
  change MemMutRange mM mN gz 8 16 at hmutN
  try dsimp only
  have hbidN : mN.blocks bid = mM.blocks bid := hmutN.2.1 bid (Ne.symm hgzbid)
  have hkN : Sem.readVal prog.tags mN bid 0 (.int .u32) = some (.int .u32 k) := by
    rw [readVal_eq_of_blocks_eq prog.tags hbidN]; exact hkM
  have hblkN : ∃ blk, mN.blocks bid = some blk := by rw [hbidN]; exact hblkM
  -- `state->x.have -= n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXHaveFd) h rfl List.not_mem_nil gzrd_field_x_have rfl ?_
  refine gzrd_nRead rfl hblkN hkN ?_
  refine StructAt.vc_compound_write_match_at (fd := gzrdXHaveFd) (off := 0)
    (oldV := Val.int .u32 (BitVec.ofNat 32 xh)) rfl hsN gzrd_field_x_have rfl rfl
    (by simp [FieldVals.set, hvh]) (fun _ hp => by cases hp) ?_
  refine vcBinary_u32_sub_gr ?_
  refine vcCast_u32 ⟨vst_int _, fun mH _ hsH hmutH => ?_⟩
  change MemMutRange mN mH gz 0 4 at hmutH
  try dsimp only
  -- `if (state->err != Z_OK) err = -1;`
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := hrw
  have hgzbM : mM.blocks gz = some gzb := hgzM.trans hgzb
  obtain ⟨gzbN, hgzbN, hmetaN, _⟩ := hmutN.2.2 gzb hgzbM
  obtain ⟨gzbH, hgzbH, hmetaH, _⟩ := hmutH.2.2 gzbN hgzbN
  have hrwH : HeapRwBlock mH gz 248 8 :=
    ⟨gzbH, hgzbH, hmetaH.2.2.2.1.trans (hmetaN.2.2.2.1.trans hgzk), hmetaH.2.2.1.trans (hmetaN.2.2.1.trans hgzp),
      by rw [hmetaH.1, hmetaN.1]; exact hgzs, by rw [hmetaH.2.1, hmetaN.2.1]; exact hgza⟩
  have hrfH : ∀ fld, ["x"].contains fld = false →
      readField? prog.tags mH (.ptr gz 0) "gz_state" fld = readField? prog.tags mR1 (.ptr gz 0) "gz_state" fld := by
    intro fld hfl
    rw [Zlib.Proof.Gzread.gzr_rf_mut hmutH hgzbN hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
        (base := 0) (by decide) (by decide) (Zlib.Proof.Gzread.gzr_gzState_disj (lo := 0) (hi := 4) ["x"] (by decide) hfl),
      Zlib.Proof.Gzread.gzr_rf_mut hmutN hgzbM hne rfl (gzStateSchemaComplete_of_init h) (gzStateLayoutOK_of_init h)
        (base := 0) (by decide) (by decide) (Zlib.Proof.Gzread.gzr_gzState_disj (lo := 8) (hi := 16) ["x"] (by decide) hfl),
      readField?_congr_block prog.tags hgzM]
  have hpathH : readField? prog.tags mH (.ptr gz 0) "gz_state" "path" = some pv := (hrfH "path" (by decide)).trans hpath
  have herrH : readIntField? prog.tags mH (.ptr gz 0) "gz_state" "err" = some errv := by
    unfold readIntField? at herr ⊢; rw [hrfH "err" (by decide)]; exact herr
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herrH
  have hsatH := (gzState_to_structAt_empty h hrwH hpathH).withField
    (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv
  have hei : (BitVec.ofInt 32 errv).toInt = errv := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatH (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_ne ?_
  rw [hei, show (BitVec.ofInt 32 (Int.ofNat 0)).toInt = 0 by decide]
  by_cases h0 : errv = 0
  · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_int_eq_zero rfl (H rv mM mN mH 0 hP hother hmutN hmutH hsH)
  · simp only [ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignStepCont_some]
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?]
    refine vcCast_int (k := .i32) rfl ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
    dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact H rv mM mN mH _ hP hother hmutN hmutH hsH

end Zlib.Proof.GzreadRd

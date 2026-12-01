import Zlib.Proof.Deflate.FlushPendingLazyC

/-!
# `flush_pending` over `DeflateStateInvLazy`, part D (`Zlib.Proof.DeflateFlushPendingLazyD`): copy (suffix `Lz`) of
`DeflateResetFlush.flushPendingPosObl_holds`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCoreLazy_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInvLazy_congr_all stackSlotExt_deflateStateInvLazy stackSlotExt_deflateStateInvLazy_back
  stackSlotExt_drop_deflateStateInvLazy FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "rd_len" : tactic => `(tactic| (
  unfold vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩))


/-- An output copy preserves the stream structure when it targets another block
or a disjoint slice of the same block. -/
theorem flushPending_stream_after_copy {tags : TypeEnv} {m m' : Mem} {sb ob : BlockId}
    {soff : Int64} {lo hi : Nat} {vals : FieldVals}
    (hs : StructAt tags m sb soff zStreamSchema true vals)
    (hmut : MemMutRange m m' ob lo hi)
    (hdisj : sb ≠ ob ∨ hi ≤ soff.toInt.toNat ∨ soff.toInt.toNat + zStreamSchema.size ≤ lo) :
    StructAt tags m' sb soff zStreamSchema true vals := by
  by_cases hne : sb ≠ ob
  · exact hs.of_memMut_ne hmut hne
  · have heq : sb = ob := by simpa using hne
    subst ob
    exact hs.of_memMut_disjoint hmut (hdisj.resolve_left (by simp))

theorem flushPendingPosObl_holdsLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FlushPendingPosOblLz h userExt := by
  intro m m1 os sb soff dw lenBv k nextOut availOut pend pend' bv bv' to0 mb0 vals1 vals2
    hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1 hbv_eq hp_eq hbb_un hun1
    hfp1 hspp1 hnhl1 heff1 hs1 hd1 hv1_no hv1_ao hv1_to hv2_pd hao_lt hpend'_lt hbv'_lt hlen hlen_pos hk_norm
  have hok_d := internalStateLayoutOK_of_init h
  have hL_ao : lenBv.toNat ≤ availOut := by rw [hlen]; exact Nat.min_le_right _ _
  have hL_pd : lenBv.toNat ≤ pend' := by rw [hlen]; exact Nat.min_le_left _ _
  obtain ⟨hwr, hdisj, hstream⟩ := hout_or.resolve_left (by omega)
  obtain ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ := hwr
  have hob_not := hdisj ob rfl
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_not
  obtain ⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩ := hob_not
  have hstreamL : ob ≠ sb ∨ ooff.toInt.toNat + lenBv.toNat ≤ soff.toInt.toNat ∨
      soff.toInt.toNat + zStreamSchema.size ≤ ooff.toInt.toNat := by
    rcases hstream ob ooff rfl with hne | hl | hr
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr hr)
  have hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact hsb
  have hob1 : m1.blocks ob = m.blocks ob :=
    hfp1.1 ob (by simp [hobk]) (fun hc => hc.elim hob_st (fun h' => hob_pb h'.2))
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd1 : pd1 = pend' := Option.some.inj (r5.symm.trans hp1)
  subst hpd1
  have hpo_lt : po1 + pd1 < 2 ^ 63 := by omega
  have hpo_toInt : (Int64.ofNat po1).toInt = (po1 : Int) := int64_ofNat_toInt_dw (by omega)
  have hread_src : Readable m1 (.ptr dw.pbufBid (Int64.ofNat po1)) pd1 :=
    ⟨dw.pbufBid, _, pblk, rfl, pb1, inBounds_iff.mpr ⟨by rw [hpo_toInt]; omega,
      by rw [hpo_toInt, Int.toNat_natCast]; omega⟩,
      fun i hi => by rw [hpo_toInt, Int.toNat_natCast]; exact pb6 i hi⟩
  have hwrit_dst : Writable m1 (.ptr ob ooff) lenBv.toNat :=
    ⟨ob, ooff, obk, rfl, hob1.trans hobk, hoperm, inBounds_mono hoin hL_ao⟩
  have hsoff0 : 0 ≤ soff.toInt := by
    obtain ⟨_, _, _, hin, _⟩ := hs1.cell; exact (inBounds_iff.mp hin).1
  have hsrw : ∃ sblk, m.blocks sb = some sblk ∧ sblk.perm = .rw := by
    obtain ⟨blk, hb, hrw, _, _⟩ := hs1.cell; exact ⟨blk, hsb1.symm.trans hb, hrw rfl⟩
  have hpo_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r4
  have hpb_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r3
  have hd1' := (hd1.withField (fld := "pending_out") (by deflate_schema_field_tac) (by exact hpo_rv)).withField
    (fld := "pending_buf") (by deflate_schema_field_tac) (by exact hpb_rv)
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hsym_tb : (Zlib.Proof.trFlushBitsSpecLazy h userExt).spec.sym = "_tr_flush_bits" :=
    (Zlib.Proof.trFlushBitsSpecLazy h userExt).sym_eq
  have hctr_mc : (flushPendingSpecsLz h userExt).toContracts "memcpy" = some fmemcpy.toCallContract := by
    dsimp only [flushPendingSpecsLz]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tb]; decide)]
    change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fmemcpy fmemcpy.sym) = _
    rw [Zlib.Proof.SpecEnv.insert_self]; rfl
  let n64 : BitVec 64 := BitVec.ofNat 64 lenBv.toNat
  have hn64_nat : n64.toNat = lenBv.toNat := by
    show (BitVec.ofNat 64 lenBv.toNat).toNat = lenBv.toNat
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lenBv_lt_dr lenBv) (by decide))
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlen_bytes, hconcr_bytes, hmc_pre⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread_src hL_pd hwrit_dst (fun e => hob_pb e.symm) hn64_nat
  -- `memcpy(strm->next_out, s->pending_out, len);`
  dsimp only [flushPendingRegs]
  rw [flushPendingTail, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  rd_arrow hs1 , hv1_no
  unfold vcCallArgs
  rd_arrow hd1' , (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
  unfold vcCallArgs vcExprR
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco_mc : Sem.coerceCallArgs m1 fmemcpy.paramTys fmemcpy.variadic
      [(.ptr ob ooff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.ptr dw.pbufBid (Int64.ofNat po1), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u32 lenBv, .int .u32)] =
      some [.ptr ob ooff, .ptr dw.pbufBid (Int64.ofNat po1), .int .u64 n64] := by
    have hp_m : fmemcpy.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_m : fmemcpy.variadic = false := rfl
    rw [hp_m, hv_m]
    have h64_r : BitVec.setWidth 64 lenBv = n64 := by
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 lenBv).toNat = n64.toNat
      rw [BitVec.toNat_setWidth, hn64_nat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lenBv_lt_dr lenBv) (by decide))
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed]
    exact congrArg (Val.int IntKind.u64) h64_r
  rw [hco_mc]; dsimp only; refine ⟨hmc_pre, ?_⟩
  rintro rv_mc m2 os2 ⟨bd', bs', od', os_', n', hargs_mc, _, hos2, hnext2, hother2, hwr2⟩
  subst os2
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' bs' os_' n'
  obtain ⟨bblk2, hbb2, hwa2⟩ := hwr2 bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmut_ob, hread_dst2, _⟩ := memcpy_post_facts hlen_bytes hconcr_bytes hbb1 hin_b1 hnext2 hother2 hbb2 hwa2
  have hm2_st : m2.blocks dw.stBid = m1.blocks dw.stBid := hother2 dw.stBid (fun e => hob_st e.symm)
  have hm2_pb : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid := hother2 dw.pbufBid (fun e => hob_pb e.symm)
  have fph0 := FPH.init (os := os) (fun e => hsb'.1 e) (flushPending_stream_after_copy hs1 hmut_ob (by
    rcases hstreamL with hne | hl | hr
    · exact Or.inl (fun h => hne h.symm)
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hr))) (hd1'.of_blocks_eq hm2_st)
  -- `strm->next_out += len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph0.sh.s1
  rd_len
  obtain ⟨hro_dst, hooff0⟩ := readable_roByteBuf_dr hread_dst2
  have hadd_no : Sem.evalPtrAdd zlibPointerConfig prog.tags m2 (.ptr ob ooff)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits lenBv : Nat) : Int) =
      some (.ptr ob (Int64.ofInt (ooff.toInt + lenBv.toNat))) :=
    hro_dst.evalPtrAdd_nat (Int.toNat_of_nonneg hooff0).symm (Nat.le_refl _) rfl
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m2, os := os }) (mv := []) (mh := []) fph0 "next_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact hv1_no
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd_no, Option.map]
  refine vcCast_of_pure (rv := .ptr ob (Int64.ofInt (ooff.toInt + lenBv.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨ob, _, rfl⟩, fun m3 fph3 => ?_⟩
  -- `s->pending_out += len;`
  have hm3_pb : m3.blocks dw.pbufBid = m1.blocks dw.pbufBid :=
    (fph3.other (by rw [hm2_pb, pb1]; rfl) (fun e => hsb'.2.2.2.2 e.symm)
      (fun e => (Zlib.Proof.TreesCore.DeflateStateInvCoreLazy.stBid_ne_pbufBid hinv1.1) e.symm)).trans hm2_pb
  obtain ⟨hro_src, _⟩ := readable_roByteBuf_dr hread_src
  have hadd_po : Sem.evalPtrAdd zlibPointerConfig prog.tags m3 (.ptr dw.pbufBid (Int64.ofNat po1))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits lenBv : Nat) : Int) =
      some (.ptr dw.pbufBid (Int64.ofNat (po1 + lenBv.toNat))) := by
    have hL' : @BitVec.toNat IntKind.u32.bits lenBv ≤ pd1 := hL_pd
    rw [(hro_src.blocks_eq hm3_pb).evalPtrAdd_nat (pos := po1) (by rw [hpo_toInt]) (by omega) rfl,
      i64_ofNat_add_dr (by omega)]
    try rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph3.sh.s2
  rd_len
  apply FPH.vc_compound2 (s := { regs := _, stack := _, mem := m3, os := os }) (mv := []) (mh := []) fph3 "pending_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by vc_field_vals_tac)
  focus (intro _ hp; cases hp)
  focus decide
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd_po, Option.map]
  refine vcCast_of_pure (rv := .ptr dw.pbufBid (Int64.ofNat (po1 + lenBv.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩, fun m4 fph4 => ?_⟩
  -- `strm->total_out += len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph4.sh.s1
  rd_len
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m4, os := os }) (mv := []) (mh := []) fph4 "total_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_to)
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m5 fph5 => ?_⟩
  -- `strm->avail_out -= len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph5.sh.s1
  rd_len
  apply FPH.vc_compound1 (s := { regs := _, stack := _, mem := m5, os := os }) (mv := []) (mh := []) fph5 "avail_out"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv1_ao)
  focus (intro _ hp; cases hp)
  focus exact hsoff0
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 (availOut - lenBv.toNat)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        exact congrArg (Val.int IntKind.u32) (sub_u32_dr availOut hao_lt lenBv hL_ao)) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m6 fph6 => ?_⟩
  -- `s->pending -= len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow fph6.sh.s2
  rd_len
  apply FPH.vc_compound2 (s := { regs := _, stack := _, mem := m6, os := os }) (mv := []) (mh := []) fph6 "pending"
  focus rfl
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus exact (by vc_field_vals_tac)
  focus (intro _ hp; cases hp)
  focus decide
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u64.usualArith .u32 = .u64 from rfl]
  simp only [IntKind.signed, Bool.false_eq_true]
  refine ⟨fun h => h.elim, ?_⟩
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat 64 (pd1 - lenBv.toNat)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        exact congrArg (Val.int IntKind.u64) (sub_u64_dr pd1 hpend'_lt lenBv hL_pd)) ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, fun m7 fph7 => ?_⟩
  -- `if (s->pending == 0) s->pending_out = s->pending_buf;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  rd_arrow fph7.sh.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u64.usualArith .i32 = .u64 from rfl]
  refine ⟨trivial, ?_⟩
  rw [valIntNum_u64_rt_dr (pd1 - lenBv.toNat) (by omega),
    show valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 by decide]
  by_cases hz : pd1 - lenBv.toNat = 0
  · rw [cmpOrd_eq_true (by omega : ((pd1 - lenBv.toNat : Nat) : Int) = 0)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    wr_arrow fph7.sh.s2
    rd_arrow fph7.sh.s2 , (by vc_field_vals_tac)
    apply FPH.vc_eq2 (s := { regs := _, stack := _, mem := m7, os := os }) (mv := []) (mh := []) fph7 "pending_out"
    focus deflate_schema_field_tac
    focus rfl
    focus rfl
    focus decide
    focus (intro _ hp; cases hp)
    focus decide
    focus rfl
    focus (simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩)
    intro m8 fph8
    dsimp only [SymState.exitBlock]
    simp only [List.length, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    refine hk_norm m8 (flushPending_pos_postLz (poF := 0) h hlib1 hinv hinv1 hsb' ⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩ hstreamL hsb1 hob1
      ⟨obk, hobk, hoperm⟩ hsrw r_no r_ao ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 heff1 hbv'_lt r4 hpo_lt hlen hlen_pos hmut_ob hread_dst2 hs1 hm2_st hother2
      fph8 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (fph8.sh.s1.readField?_eq (fld := "next_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fph8.sh.s1.readNatField?_u32 (fld := "avail_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat32_sub_dr hao_lt hL_ao))
      ⟨_, fph8.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac) rfl⟩
      (fph8.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat64_sub_dr hpend'_lt hL_pd))
      (fph8.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fun _ => rfl) (fun hne => absurd hz hne))
  · rw [cmpOrd_eq_false (by omega : ((pd1 - lenBv.toNat : Nat) : Int) ≠ 0)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    refine hk_norm m7 (flushPending_pos_postLz (poF := po1 + lenBv.toNat) h hlib1 hinv hinv1 hsb' ⟨hob_st, hob_win, hob_prev, hob_head, hob_pb⟩ hstreamL hsb1 hob1
      ⟨obk, hobk, hoperm⟩ hsrw r_no r_ao ⟨ob, ooff, obk, rfl, hobk, hoperm, hoin⟩ hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 heff1 hbv'_lt r4 hpo_lt hlen hlen_pos hmut_ob hread_dst2 hs1 hm2_st hother2
      fph7 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp)
      (fph7.sh.s1.readField?_eq (fld := "next_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fph7.sh.s1.readNatField?_u32 (fld := "avail_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat32_sub_dr hao_lt hL_ao))
      ⟨_, fph7.sh.s1.readNatField?_u64 (fld := "total_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac) rfl⟩
      (fph7.sh.s2.readNatField?_u64 (fld := "pending") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
        (toNat_ofNat64_sub_dr hpend'_lt hL_pd))
      (fph7.sh.s2.readField?_eq (fld := "pending_out") rfl (by deflate_schema_field_tac) (by vc_field_vals_tac))
      (fun h0 => absurd h0 hz) (fun _ => rfl))

end Zlib.Proof

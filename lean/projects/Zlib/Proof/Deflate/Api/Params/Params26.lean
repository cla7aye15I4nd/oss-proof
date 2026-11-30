import Zlib.Proof.Deflate.Api.Params.Params25

/-!
# `deflateParams` segment 4c (`Zlib.Proof.DeflateApiParams26`): `CLEAR_HASH(s)` (old level 0, `matches ≥ 2`)

The VC steps are those of `dapi_clear_hash_vc` (`DeflateApiSetDict7`, from `lm_init`) for the `deflateParams`
registers; the zeroed `head` table gives the new-level chains by `dap_chain_of_zero_head`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateApi

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dap_ctr_memset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) :
    (dapSpecs h userExt fd).toContracts "memset" =
      some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract := by
  dsimp only [dapSpecs]
  rw [SpecEnv.toContracts_apply]
  rw [show "memset" = (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).sym
    from rfl, Zlib.Proof.SpecEnv.insert_self]
  rfl

set_option maxHeartbeats 20000000 in
theorem dap_clear_vc {prog : Prog} {gEnv : Env} {m0 m_cur : Mem}
    {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {st lv' : BitVec IntKind.i32.bits} {fnm : String}
    {dw : DeflateWitness} {hsize : Nat} {hblk0 : Block}
    {vals_pre : FieldVals} {wPre : List String} {m : Mem} {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hctr_ms : (dapSpecs h userExt fd).toContracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (shb_pre : SymHeap1B prog.tags m os m_cur os dw.stBid 0 internalStateSchema vals_pre wPre)
    (hne_sh : dw.stBid ≠ dw.headBid)
    (hh_bounds : 256 ≤ hsize ∧ hsize ≤ 65536)
    (hhb0 : m.blocks dw.headBid = some hblk0)
    (hhp0 : hblk0.perm = .rw)
    (hhsz0 : 2 * hsize ≤ hblk0.size)
    (hheven0 : hblk0.baseAddr.toNat % 2 = 0)
    (hv_hd : vals_pre "head" = some (.ptr dw.headBid 0))
    (hv_hs : vals_pre "hash_size" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits hsize)))
    (hcont : ∀ m_h2 m_sl hblk1 hblk2,
      m_cur.blocks dw.headBid = some hblk0 →
      m_h2.blocks dw.headBid = some hblk2 →
      m_h2.blocks dw.stBid = m_cur.blocks dw.stBid →
      MemMutRange m_cur m_h2 dw.headBid 0 (2 * hsize) →
      BlockWrittenAt hblk0 hblk1 (Int64.ofNat (2 * (hsize - 1))) (Mem.encodeInt .u16 0#16) →
      BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (.byte 0)) →
      (∀ i < hsize, Sem.readVal prog.tags m_h2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) →
      StructAt prog.tags m_h2 dw.stBid 0 internalStateSchema true vals_pre →
      SymHeap1B prog.tags m_h2 os m_sl os dw.stBid 0 internalStateSchema
        (vals_pre.set "slid" (.int .i32 0)) ["slid"] →
      k.normal { regs := dapRegs3 sb soff lv' st dw.stBid fnm, stack := [], mem := m_sl, os := os }) :
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32) k
      { regs := dapRegs3 sb soff lv' st dw.stBid fnm, stack := [], mem := m_cur, os := os } dapClearStmt := by
  dsimp only [dapCfg, dapClearStmt, dapIf2, dapInnerThen, dapInnerIf, dapLevelThen, dapStmts, dapAnn, dapCfg,
    deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq,
    List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [List.drop]
  let fmemset := memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  rw [vcStmtGen_doWhileLoop_mk]
  refine ⟨⟨rfl, rfl⟩, fun n_do s_do ⟨hs_do, hn_do⟩ => ?_⟩
  subst hs_do hn_do
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  have hm1_hd : m_cur.blocks dw.headBid = some hblk0 :=
    (shb_pre.sh.eff_block.2.2.1 dw.headBid (by simp [hhb0]) (touchesBlock_nil _) hne_sh.symm id).trans hhb0
  have hsub1_32 : (BitVec.ofNat 32 hsize - 1#32).toNat = hsize - 1 := by
    change ((4294967296 - 1 + hsize % 4294967296) % 4294967296) = hsize - 1; omega
  have hsub1_toNat : (BitVec.ofNat IntKind.u32.bits hsize -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = hsize - 1 := hsub1_32
  have hadd_hd : Sem.evalPtrAdd zlibPointerConfig prog.tags m_cur (.ptr dw.headBid 0)
      (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) ((hsize - 1 : Nat) : Int) =
      some (.ptr dw.headBid (Int64.ofNat (2 * (hsize - 1)))) :=
    evalPtrAdd_u16_even hm1_hd (by omega) rfl
  obtain ⟨m_h1, hblk1, hwv_h1, hmb_h1, hwa_h1, hmut_h1, _, _⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := .typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))
      (k := hsize - 1) (val := 0#16) hm1_hd hhp0 hheven0 (by omega) rfl rfl
  unfold vcExprDiscard vcExprL
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb_pre.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hd) ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb_pre.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hs) ?_
  dapi_steps
  rw [hsub1_toNat, hadd_hd]
  dsimp only
  unfold vcExprR vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast, isAggTy, CTy.unqual]
  refine ⟨⟨hblk0, hm1_hd⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 0#16)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum]) ?_
  rw [hwv_h1]; dsimp only
  refine ⟨⟨0#16, rfl⟩, ?_⟩
  have hs_h1 : StructAt prog.tags m_h1 dw.stBid 0 internalStateSchema true _ :=
    shb_pre.sh.sAt.of_blocks_eq (hmut_h1.2.1 dw.stBid hne_sh)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memset_not_global memset_not_enum h.prog_fnProtos_memset ?_
  dsimp only [CTy.unqual]; rw [hctr_ms]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs vcExprR
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_h1
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hd) ?_
  unfold vcCallArgs; dapi_steps; unfold vcCallArgs
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_h1
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hs) ?_
  dapi_steps
  have hty_head_deref : Sem.exprType? prog.tags
      (SymState.typeEnv
        { regs := dapRegs3 sb soff lv' st dw.stBid fnm
          stack := []
          mem := m_h1
          os := os } gEnv)
      prog.fnProtos (.paren (.deref (.paren (.arrow (.var "s") "head")))) =
      some (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) := by
    have hfl_hd : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "head" =
        some (120, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))) := by
      rw [← fieldLayout?_unqual]; exact hok_d.fieldLayoutSome
        ⟨"head", 120, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))), 8, 8⟩
        (StructSchema.field?_mem (fld := "head") (by deflate_schema_field_tac)).1
    simp [Sem.exprType?, SymState.typeEnv, CTy.decay, CTy.unqual, hfl_hd, List.lookup, dapRegs3]
  rw [hty_head_deref]; dsimp only
  have hsz_posf : sizeofTy prog.tags (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) = 2 := by
    rw [← sizeofTy_unqual]; dsimp only [CTy.unqual]; rw [sizeofTy_int]; rfl
  rw [hsz_posf, hsub1_toNat]
  have hmul_sz : BitVec.ofInt IntKind.u64.bits ((hsize - 1 : Nat) : Int) * BitVec.ofNat IntKind.u64.bits 2 =
      BitVec.ofNat 64 (2 * (hsize - 1)) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofInt 64 ((hsize - 1 : Nat) : Int) * BitVec.ofNat 64 2).toNat =
      (BitVec.ofNat 64 (2 * (hsize - 1))).toNat
    simp only [BitVec.ofInt_natCast, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [hmul_sz]
  have hco_ms : Sem.coerceCallArgs m_h1 fmemset.paramTys fmemset.variadic
      [(.ptr dw.headBid 0, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))),
       (.int .i32 0, .int .i32),
       (.int .u64 (BitVec.ofNat 64 (2 * (hsize - 1))), .int .u64)] =
      some [.ptr dw.headBid 0, .int .i32 0, .int .u64 (BitVec.ofNat 64 (2 * (hsize - 1)))] := by
    have hp_ms : fmemset.paramTys = [.ptr .void, .int .i32, .int .u64] := rfl
    have hv_ms : fmemset.variadic = false := rfl
    rw [hp_ms, hv_ms]
    have h64_id2 : BitVec.ofNat IntKind.u64.bits (BitVec.ofNat 64 (2 * (hsize - 1))).toNat =
        BitVec.ofNat 64 (2 * (hsize - 1)) := (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact congrArg _ h64_id2
  rw [hco_ms]; dsimp only
  have hn_ms_toNat : (BitVec.ofNat 64 (2 * (hsize - 1))).toNat = 2 * (hsize - 1) := by
    simp; omega
  have hwr_ms : Libc.validWritableRange m_h1 dw.headBid 0 (BitVec.ofNat 64 (2 * (hsize - 1))).toNat = true := by
    rw [hn_ms_toNat, validWritableRange_iff]
    refine ⟨hblk1, hmb_h1, hwa_h1.1.2.2.1.trans hhp0, inBounds_iff.mpr ⟨by decide, ?_⟩⟩
    rw [show (0 : Int64).toInt.toNat = 0 from rfl, Nat.zero_add, hwa_h1.1.1]; omega
  refine ⟨⟨dw.headBid, 0, 0, BitVec.ofNat 64 (2 * (hsize - 1)), rfl, hwr_ms⟩, ?_⟩
  intro rv_ms m_h2 os_h2 hpo_ms
  rcases hpo_ms with ⟨bd', od', c', n', hargs_ms, _, hos_ms, hnext2, hother2, hwr2⟩
  subst os_h2
  injection hargs_ms with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; have e_c := eq_of_heq (Val.int.inj e1).2
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' c' n'
  obtain ⟨hblk2, hmb_h2, hwa_h2⟩ := hwr2 hblk1 hmb_h1
  rw [hn_ms_toNat] at hwa_h2
  change BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (MemByte.byte 0)) at hwa_h2
  obtain ⟨hmut_hd, hhd_zero⟩ := clear_hash_head_zero (tags := prog.tags)
    (by omega) hhsz0 hheven0 hm1_hd hmb_h1 hmb_h2 hmut_h1 hwa_h1 hnext2 hother2 hwa_h2
  have hm_h2_st : m_h2.blocks dw.stBid = m_cur.blocks dw.stBid :=
    (hother2 dw.stBid hne_sh).trans (hmut_h1.2.1 dw.stBid hne_sh)
  have hs_h2 := shb_pre.sh.sAt.of_blocks_eq hm_h2_st
  have shb : SymHeap1B prog.tags m_h2 os m_h2 os dw.stBid 0 internalStateSchema _ [] :=
    SymHeap1B.init hs_h2
  shb_write_lhs shb
  unfold vcExprR; dsimp only [Sem.ofIntCast]
  apply shb_vc_assign_eq shb "slid"
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus rfl
  focus exact ⟨_, rfl⟩
  clear shb; intro m_sl shb
  dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk,
    SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map,
    freeStack_nil, contPost_normal_mk]
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact hcont m_h2 m_sl hblk1 hblk2 hm1_hd hmb_h2 hm_h2_st hmut_hd hwa_h1 hwa_h2 hhd_zero hs_h2 shb

theorem dap_le_of_mut {m m' : Mem} {os : OSState} {b : BlockId} {lo hi : Nat}
    (hm : MemMutRange m m' b lo hi) (hb : (m.blocks b).isSome = true) :
    LocalEffect m m' os os [] (fun x => x = b) (fun _ => False) (fun _ => False) := by
  refine ⟨hm.1, rfl, fun x _ _ hmb _ => hm.2.1 x hmb, fun x blk hx ht _ => ?_, fun x hf => hf.elim,
    fun x blk hn hs => ?_⟩
  · rcases ht with ht | rfl
    · exact absurd ht (touchesBlock_nil _)
    · obtain ⟨blk', h1, h2, _⟩ := hm.2.2 blk hx
      exact ⟨blk', h1, h2, fun hn => absurd rfl hn⟩
  · have hne : x ≠ b := by rintro rfl; rw [hn] at hb; cases hb
    rw [hm.2.1 x hne, hn] at hs; cases hs

theorem dap_bytes_mid_slid {tags : TypeEnv} {m2 m3 : Mem} {b : BlockId}
    (hok : StructLayoutOK tags internalStateSchema)
    (hout : StBytesOutside m2 m3 b 0 internalStateSchema ["slid"])
    (hsome : ∀ blk, m2.blocks b = some blk → ∃ blk', m3.blocks b = some blk') :
    MidBytesEq m2 m3 b := by
  intro blk hblk
  obtain ⟨blk', hblk'⟩ := hsome blk hblk
  obtain ⟨hmeta, hbytes⟩ := hout blk blk' hblk hblk'
  refine ⟨blk', hblk', hmeta, fun i _ h2 => hbytes i fun f hf hmem => ?_⟩
  have hfeq := hok.field?_of_mem hf
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, Nat.zero_add]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rw [hmem] at hfeq
  have hfd : internalStateSchema.field? "slid" = some ⟨"slid", 5960, .int .i32, 4, 4⟩ := by
    deflate_schema_field_tac
  rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega

theorem dapClearHyp_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : DapClearHyp h userExt fd := by
  intro K m mc m1 os sb soff lv st lv' dw k fnm mt ctx hmt hmt2
  obtain ⟨hpre, hinv, hmu, hlibc, a1, a2, a3, a4, hlv, hk9, hmid, hl0, hnz⟩ := ctx
  obtain ⟨hpo1, hinv1, hslk1, hlib1⟩ := dap_mid_basics hpre hinv hmu hlibc hmid
  have hmA := dap_matchAvail hk9 a1 a2 hmu hinv hinv1 hlv hmid
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv1.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, _, ⟨n8, _⟩, _, _⟩ := hnd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsc, hw, _⟩ := hinv1.1
  obtain ⟨wb, ws1, _, _, _, rws1, _, _, h9, h15, hws, _, _, _, _, rprev1, hpb, hpba, hpnp, hhash, _⟩ := hw
  obtain ⟨_, hb, hs1, _, _, hblk, _, _, rhs1, _, _, h8, h16, hhs, _, _, _, _, rhead1, hmb, k1, k2, k3, k4, k5, _⟩ :=
    hhash
  have hh1 : 2 ^ 8 ≤ hs1 := hhs ▸ Nat.pow_le_pow_right (by decide) h8
  have hh2 : hs1 ≤ 2 ^ 16 := hhs ▸ Nat.pow_le_pow_right (by decide) h16
  have hwpos : 0 < ws1 := by rw [hws]; exact Nat.pow_pos (by decide)
  have hsa := ((dap_stCell h hinv1).withField (fld := "head") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rhead1)).withField (fld := "hash_size")
      (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac)
        (dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl rhs1))
  refine dap_clear_vc h userExt fd (dap_ctr_memset h userExt fd) hok_d (SymHeap1B.init (os := os) hsa) n3
    ⟨by omega, by omega⟩ hmb k2 k3 k5 (by simp [FieldVals.set]) (by simp [FieldVals.set]) ?_
  intro m_h2 m_sl hblk1 hblk2 _ hmb2 hm_h2_st hmut_hd hwa_h1 hwa_h2 hhd_zero hs_h2 shb
  have hle1 := dap_le_of_mut (os := os) hmut_hd (by simp [hmb])
  have hle := LocalEffect.trans_blocks_noAlloc hle1 shb.sh.eff_block
    (S := fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inl h)
  have hFs : ∀ fld, fld ≠ "slid" → readField? prog.tags m_sl (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (shb.sh.readField?_unchanged hcomp rfl (by simpa using hf)).trans (readField?_congr_block _ hm_h2_st)
  have hN : ∀ fld, fld ≠ "slid" → readNatField? prog.tags m_sl (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [hFs f hf]
  have hI : ∀ fld, fld ≠ "slid" → readIntField? prog.tags m_sl (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [hFs f hf]
  have hhd3 : m_sl.blocks dw.headBid = m_h2.blocks dw.headBid :=
    shb.sh.eff_block.2.2.1 _ (by simp [hmb2]) (touchesBlock_nil _) (Ne.symm n3) id
  obtain ⟨pb, hpbm, pk, pp, psz, pal⟩ := hpb
  have hpv3 : m_sl.blocks dw.prevBid = m1.blocks dw.prevBid :=
    (shb.sh.eff_block.2.2.1 _ (by rw [hmut_hd.2.1 _ n8]; simp [hpbm]) (touchesBlock_nil _) (Ne.symm n2) id).trans
      (hmut_hd.2.1 _ n8)
  have hzero : ∀ i < hs1, Sem.readVal prog.tags m_sl dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      some (.int .u16 0#16) := fun i hi => by rw [readVal_eq_of_blocks_eq _ hhd3]; exact hhd_zero i hi
  have hm2 : BlockMetaEq hblk hblk2 := by
    have e1 := hwa_h1.1; have e2 := hwa_h2.1
    exact ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.1.trans e1.2.2.1, e2.2.2.2.1.trans e1.2.2.2.1,
      e2.2.2.2.2.trans e1.2.2.2.2⟩
  have hfresh : (m0.blocks dw.headBid).isSome = false := by
    obtain ⟨_, sp0, lv0, st0, ea, hst⟩ := hpre
    injection ea with ea1 _; subst ea1
    rcases hst with hbad | ⟨sb0, soff0, dw0, _, _, _, _, _, _, hpt0, _, hinvm, _, _, _, _, _, _, _, _, hfr, _⟩
    · cases hbad
    injection hpt0 with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinvm hinv; subst e3
    have hf := (hfr dw0.headBid (by simp [DeflateWitness.ownedList])).1
    cases h0 : m0.blocks dw0.headBid <;> simp_all
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m_h2 os :=
    LocalEffect.to_libGlobalsOk hlib1 hle1 (fun b hm0 _ => ⟨touchesBlock_nil b,
      ⟨fun (hb : b = dw.headBid) => (by rw [hb, hfresh] at hm0; simp at hm0), id⟩⟩)
  refine ⟨_, rfl, hpre, hpo1, hinv1, hslk1, shb.sh.libGlobalsOk hlib2, hle, ?_, ?_,
    (shb.sh.sAt.weaken_vals), ⟨a1, a2, a3, a4⟩, hnz,
    ⟨0, shb.sh.sAt.readIntField?_i32 (fld := "slid") (hf := by deflate_schema_field_tac) (hz := by decide), Or.inl rfl⟩,
    fun w hw' => ?_, fun w hz hw' hz' => ?_, fun w hz ss' ins' f1 f2 f3 f4 => ?_,
    fun hz ss' lk' f1 _ _ => ?_, ?_, ?_⟩
  · exact fun fld hf => hFs fld (fun he => hf (he ▸ by simp [dapW]))
  · intro blk hb1
    obtain ⟨blk3, hb3, hmeta3, hy3⟩ := dap_bytes_mid_slid hok_d shb.bytesOut (fun _ _ => shb.sh.sAt.blk_some) blk
      (hm_h2_st.trans hb1)
    exact ⟨blk3, hb3, hmeta3, hy3⟩
  · rw [rws1] at hw'; injection hw' with e; subst e
    refine ⟨⟨pb, hpv3.trans hpbm, pk, pp, psz, pal⟩, fun pblk hp => hpba pblk (hpv3 ▸ hp), hpnp.congr_block hpv3⟩
  · rw [rws1] at hw'; injection hw' with e; subst e
    rw [rhs1] at hz'; injection hz' with e; subst e
    refine ⟨hblk2, hhd3.trans hmb2, hm2.2.2.2.1.trans k1, hm2.2.2.1.trans k2, by rw [hm2.1]; exact k3,
      by rw [hm2.2.1]; exact k4, by rw [hm2.2.2.2.2]; exact k5, fun i hi => ⟨0#16, hzero i hi, by simp; omega⟩⟩
  · rw [hN _ (by decide)] at f1 f2 f3 f4
    rw [rws1] at f1; injection f1 with e; subst e
    rw [rhs1] at f2; injection f2 with e; subst e
    exact dap_chain_of_zero_head hzero
  · -- head horizon after `CLEAR_HASH`: every entry is 0
    rw [hN _ (by decide)] at f1
    rw [rhs1] at f1; injection f1 with e; subst e
    exact fun i hi => ⟨0#16, hzero i hi, Or.inl rfl⟩
  · intro ml ma lk lf bs ss' ins' f1 f2 f3 f5 f6 f7 f8
    rw [hN _ (by decide)] at f1 f3 f7 f8; rw [hI _ (by decide)] at f2 f5 f6
    obtain ⟨_, _, _, _, sg1, _, _, _, _, _, _, _, rsg1, _, _⟩ := hsc
    obtain ⟨c1, c2, c3⟩ := hinv1.2.1.2.2 ml ma lk 0 sg1 lf bs ss' ins' f1 f2 f3 hl0 rsg1 f5 f6 f7 f8
    refine ⟨c1, fun hma => ?_, c3⟩
    obtain ⟨_, _, _, hlf, hbs⟩ := c2 hma
    obtain ⟨h4, hs2', hs3'⟩ := hmA ma f2 hma
    exact ⟨h4, hs2', hs3', hlf, hbs⟩
  · intro lk lf bs ss' f1 f2 f3 f4
    rw [hN _ (by decide)] at f1 f4; rw [hI _ (by decide)] at f2 f3
    exact (hinv1.2.2.2 lk 0 lf bs ss' f1 hl0 f2 f3 f4).2

end Zlib.Proof.DeflateApiParams

import Zlib.Proof.Deflate.Api.Set.Dict6

/-!
# `deflateSetDictionary`: `CLEAR_HASH(s); s->strstart = 0; s->block_start = 0L; s->insert = 0;`
(`Zlib.Proof.DeflateApiSetDict7`), proving `SDClearSeg`

`dapi_clear_hash_vc` is the `CLEAR_HASH` step of `lm_init` (`DeflateStateInit`) restated for the
`deflateSetDictionary` registers.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

variable {L1 L2 : LoopAnn}

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 20000000 in
/-- Step `CLEAR_HASH(s)` (`head[hash_size - 1] = 0; memset(...); slid = 0`) inside `lm_init`. -/
theorem dapi_clear_hash_vc {prog : Prog} {gEnv : Env} {m0 m m_cur : Mem}
    {dictPtr strmPtr : Val} {dlen : BitVec IntKind.u32.bits} {wbv : BitVec IntKind.i32.bits}
    {os0 os : OSState} {contracts : ContractEnv}
    {dw : DeflateWitness} {hsize : Nat} {hblk0 : Block}
    {vals_pre : FieldVals} {wPre : List String} {r0 : AnnStmt} {rtail : List AnnStmt}
    {retTy : CTy} {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hok_d : StructLayoutOK prog.tags internalStateSchema)
    (shb_pre : SymHeap1B prog.tags m os m_cur os dw.stBid 0 internalStateSchema vals_pre wPre)
    (hne_sh : dw.stBid ≠ dw.headBid)
    (hh_bounds : 256 ≤ hsize ∧ hsize ≤ 65536)
    (_hh_lt32 : hsize < 2 ^ IntKind.u32.bits)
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
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := [("next", .undef, (CTy.int IntKind.u8).const_.ptr),
     ("avail", .undef, .int .u32), ("wrap", .int .i32 wbv, .int .i32),
     ("n", .undef, .typedef "uInt" (.int .u32)),
     ("str", .undef, .typedef "uInt" (.int .u32)),
     ("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
     ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
     ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
     ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
          stack := [], mem := m_sl, os := os } (r0 :: rtail)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("next", .undef, (CTy.int IntKind.u8).const_.ptr),
     ("avail", .undef, .int .u32), ("wrap", .int .i32 wbv, .int .i32),
     ("n", .undef, .typedef "uInt" (.int .u32)),
     ("str", .undef, .typedef "uInt" (.int .u32)),
     ("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
     ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
     ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
     ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := m_cur, os := os }
      (.doWhileLoop
        (.block
          [.expr (.assign .eq (.index (.arrow (.var "s") "head")
             (.binary .sub (.arrow (.var "s") "hash_size") (.lit 1 .i32 .none .dec none)))
             (.lit 0 .i32 .none .dec none)),
           .expr (.call (.var "memset")
             [.paren (.arrow (.var "s") "head"),
              .lit 0 .i32 .none .dec none,
              .paren (.paren (.binary .mul
                (.cast (.int .u32) (.paren (.binary .sub (.arrow (.var "s") "hash_size") (.lit 1 .i32 .none .dec none))))
                (.sizeOfExpr (.paren (.deref (.paren (.arrow (.var "s") "head")))))))]),
           .expr (.assign .eq (.arrow (.var "s") "slid") (.lit 0 .i32 .none .dec none))])
        (.lit 0 .i32 .none .dec none)
        (fun s0 n s1 => s1 = s0 ∧ n = 0) (fun _ => 0) :: r0 :: rtail) := by
  let fmemset := memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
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
        { regs := [("next", .undef, (CTy.int IntKind.u8).const_.ptr),
     ("avail", .undef, .int .u32), ("wrap", .int .i32 wbv, .int .i32),
     ("n", .undef, .typedef "uInt" (.int .u32)),
     ("str", .undef, .typedef "uInt" (.int .u32)),
     ("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
     ("dictLength", .int .u32 dlen, .typedef "uInt" (.int .u32)),
     ("dictionary", dictPtr, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
     ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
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
    simp [Sem.exprType?, SymState.typeEnv, CTy.decay, CTy.unqual, hfl_hd, List.lookup]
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
  exact ⟨fun hc => False.elim (hc rfl), fun _ =>
    hcont m_h2 m_sl hblk1 hblk2 hm1_hd hmb_h2 hm_h2_st hmut_hd hwa_h1 hwa_h2 hhd_zero hs_h2 shb⟩



set_option hygiene false in
local macro "sd_shb_step " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide) | (intro _p _hp; cases _hp))
  focus (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

set_option maxHeartbeats 40000000 in
theorem sdClearSeg_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : SDClearSeg h userExt := by
  intro k mc os sb soff dw dictB dictOff dlen w mR m1 m2 hsize hlib htc hdw hent hsb_not hni hai hti hrd hdisj hw hg
    hro hmut1 hmut2 hsS2 hhs hk
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsize, wmask, winSize, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, ⟨insH, hbits, hsize', hmask, hshift, hblk, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, ghd, ghb, ghk, ghp, ghsz, ghal, ghba, ghv⟩, _⟩, _⟩ := hdw.1
  rw [hhs] at g3; injection g3 with e; subst e
  have hsb_st : sb ≠ dw.stBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
  have hsb_hd : sb ≠ dw.headBid := fun e => hsb_not (by rw [e]; simp [DeflateWitness.ownedList])
  have hne_sh : dw.stBid ≠ dw.headBid := fun e => by
    have := hdw.1.1; simp [DeflateWitness.ownedList, e] at this
  obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
  have hst1 : m1.blocks dw.stBid = some stblk := by
    rw [hmut1.2.1 _ (Ne.symm hsb_st), hro.2.1 _ (mem_lt_nextBlock hstb)]; exact hstb
  have hhb2 : m2.blocks dw.headBid = some hblk := by
    rw [hmut2.2.1 _ (Ne.symm hne_sh), hmut1.2.1 _ (Ne.symm hsb_hd), hro.2.1 _ (mem_lt_nextBlock ghb)]; exact ghb
  have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
  rw [hstb] at hb'; cases hb'
  have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
    have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  have hsz1 : 5968 ≤ stblk.size := by
    have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  obtain ⟨blk2, hb2, hm2, hby2⟩ := hmut2.2.2 stblk hst1
  have rdS : ∀ (f : String) (fd : FieldDesc), internalStateSchema.field? f = some fd →
      (∀ e n, fd.ty.unqual ≠ .array e n) → (fd.off + fd.sz ≤ 48 ∨ 52 ≤ fd.off) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" f =
        readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f fd hf hna hdis =>
    dapi_readField_cross_part hok_d hstb hb2 hba1 (by rw [hm2.2.2.2.2]; exact hba1) hsz1
      (by rw [hm2.1]; exact hsz1) hf hna (fun i h1 h2 => hby2 i (by show i < 0 + 48 ∨ 0 + 48 + 4 ≤ i; omega))
  have hhd_rf := (rdS "head" (dcFd "head") rfl (fun e n hh => by cases hh) (Or.inr (by decide))).trans ghd
  have hhs_rf := (rdS "hash_size" (dcFd "hash_size") rfl (fun e n hh => by cases hh) (Or.inr (by decide))).trans
    (readField?_u32_of_readNatField? (fd := dcFd "hash_size") hok_d rfl rfl rfl hhs)
  have hsA2 := (hsS2.withField (fld := "head") (fd := dcFd "head") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hhd_rf)).withField (fld := "hash_size") (fd := dcFd "hash_size") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hhs_rf)
  have hb16 : hsize ≤ 65536 := by rw [g8]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) g7) (by decide)
  have hb256 : 256 ≤ hsize := by rw [g8]; exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) g6)
  rw [show sdClearAnn = .block [.doWhileLoop _ _ (fun s0 n s1 => s1 = s0 ∧ n = 0) (fun _ => 0), _, _, _] from rfl]
  dsimp only [sdStateW]
  rw [vcStmtGen_block_cons_mk]
  refine dapi_clear_hash_vc h userExt (sdSpecs_ms h userExt) hok_d (SymHeap1B.init hsA2) hne_sh ⟨hb256, hb16⟩
    (by simp only [IntKind.bits]; omega) hhb2 ghp ghsz ghba (by vc_field_vals_tac) (by vc_field_vals_tac) ?_
  intro m_h2 m_sl hblk1 hblk2' hm1 hmb2 hst2 hmut_hd hwa1 hwa2 hzero hs_h2 shb
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
  sd_shb_step shb , "strstart"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
  sd_shb_step shb , "block_start"
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
  sd_shb_step shb , "insert"
  dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
  have hm2h2 : ∀ b, b ≠ dw.headBid → m_h2.blocks b = m2.blocks b := hmut_hd.2.1
  have hfr : ∀ b, (m_h2.blocks b).isSome = true → b ≠ dw.stBid → m_cur.blocks b = m_h2.blocks b := fun b hb hbs =>
    shb.sh.eff.2.2.1 b hb (fun ⟨r, hr, hrb⟩ => by simp at hr; subst hr; exact hbs hrb.symm) id id
  have hhd_cur : m_cur.blocks dw.headBid = m_h2.blocks dw.headBid :=
    hfr _ (by rw [hmb2]; rfl) (Ne.symm hne_sh)
  have rdF : ∀ (f : String) (v : Val), internalStateSchema.field? f = some (dcFd f) →
      Sem.readVal prog.tags m_cur dw.stBid (Int64.ofInt ((0 : Int64).toInt + (dcFd f).off)) (dcFd f).ty = some v →
      readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" f = some v := by
    intro f v hf hrv
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") f = some ((dcFd f).off, (dcFd f).ty) := by
      have := hok_d.fieldLayoutSome _ (StructSchema.field?_mem hf).1
      rw [(StructSchema.field?_mem hf).2] at this; exact this
    unfold readField?; rw [hfl]; exact hrv
  refine hk m_cur ⟨Nat.le_trans hmut_hd.1 shb.sh.eff.1, fun b hb hbs hbh => ?_, fun blk hb => ?_,
    fun i hi => ?_, fun blk2' hb2' => ?_, ?_, ?_, ?_, ?_, fun b blk hb2n hb3 => ?_⟩
  · rw [hfr b (by rw [hm2h2 b hbh]; exact hb) hbs, hm2h2 b hbh]
  · rw [hhb2] at hb; injection hb with e; subst e
    exact ⟨_, hhd_cur.trans hmb2, hwa1.1.trans hwa2.1⟩
  · rw [readVal_eq_of_blocks_eq prog.tags hhd_cur]; exact hzero i hi
  · rw [hb2] at hb2'; injection hb2' with e; subst e
    obtain ⟨blk3, hb3⟩ := shb.sh.sAt.blk_some
    have hbo := shb.bytesOut blk2 blk3 (by rw [hst2]; exact hb2) hb3
    refine ⟨blk3, hb3, hbo.1, fun i h1 h2 h3 h4 => hbo.2 i (fun f hf hw => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [internalStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hw <;> (rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega)
  · unfold readIntField?
    rw [rdF "slid" _ rfl (shb.sh.sAt.readField (fld := "slid") (fd := dcFd "slid") rfl (by vc_field_vals_tac))]; rfl
  · unfold readNatField?
    rw [rdF "strstart" _ rfl (shb.sh.sAt.readField (fld := "strstart") (fd := dcFd "strstart") rfl (by vc_field_vals_tac))]; rfl
  · unfold readIntField?
    rw [rdF "block_start" _ rfl (shb.sh.sAt.readField (fld := "block_start") (fd := dcFd "block_start") rfl (by vc_field_vals_tac))]; rfl
  · unfold readNatField?
    rw [rdF "insert" _ rfl (shb.sh.sAt.readField (fld := "insert") (fd := dcFd "insert") rfl (by vc_field_vals_tac))]; rfl
  · have hne : b ≠ dw.headBid := fun e => by subst e; rw [hhb2] at hb2n; cases hb2n
    have hbh2 : m_h2.blocks b = none := (hm2h2 b hne).trans hb2n
    obtain ⟨h1, h2, h3⟩ := shb.sh.eff.2.2.2.2.2 b blk hbh2 hb3
    refine ⟨Nat.le_trans hmut_hd.1 h1, h2, ?_⟩
    rcases h3 with h3 | ⟨h3, _⟩
    · exact h3
    · exact h3.elim

theorem deflateSetDictionary_safe_of_rest3' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hr3 : SDRest3Seg h userExt L1 L2) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_rest3 h (sdClearSeg_holds h userExt) hr3

end Zlib.Proof.DeflateApi

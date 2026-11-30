import Zlib.Proof.Deflate.Main.DispH
import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `deflate()` — `CLEAR_HASH(s)` in the `block_done` branch (`Zlib.Proof.DeflateMainDoneCH`)

`dm_clear_hash_vc`: the `CLEAR_HASH` `do { head[hash_size-1] = NIL; memset(head, 0, …); slid = 0; } while (0)`
with the trivial `dmCfgH` invariant, for the dispatch registers; the continuation receives the cleared head
table (`clear_hash_head_zero`: every `head[i] = 0` for `i < hash_size`).  The proof is the deflateSetDictionary
agent's `dapi_clear_hash_vc` (`DeflateApiSetDict7`) re-stated for these registers.  `dm_ctr_memset` is the
`memset` contract lookup in `deflateMainSpecs`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

local macro "dm_ch_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dm_ctr_memset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "memset" =
      some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  rw [show "memset" = (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).sym
    from rfl, Zlib.Proof.SpecEnv.insert_self]
  rfl

set_option maxHeartbeats 20000000 in
/-- `CLEAR_HASH(s)` with the trivial loop invariant, for the dispatch registers. -/
theorem dm_clear_hash_vc {prog : Prog} {gEnv : Env} {m0 m m_cur : Mem}
    {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val}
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
        { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)],
          stack := [], mem := m_sl, os := os } (r0 :: rtail)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)],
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
  dm_ch_steps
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
  unfold vcCallArgs; dm_ch_steps; unfold vcCallArgs
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl hs_h1
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hv_hs) ?_
  dm_ch_steps
  have hty_head_deref : Sem.exprType? prog.tags
      (SymState.typeEnv
        { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]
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


/-- A field descriptor of `internal_state`. -/
def dmFd (n : String) : FieldDesc := (internalStateSchema.field? n).getD ⟨"", 0, .void, 0, 0⟩

/-- `CLEAR_HASH(s)` from the state invariant: the `head` block facts come from `DeflateStateInv`; the
continuation gets the cleared table (`∀ i < hash_size, head[i] = 0`) and the slid write. -/
theorem dm_clear_hash_inv {prog : Prog} {gEnv : Env} {m0 mX : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val}
    {contracts : ContractEnv} {dw : DeflateWitness} {strm : Val} {r0 : AnnStmt} {rtail : List AnnStmt}
    {retTy : CTy} {k : ContPost}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hdw : DeflateStateInv prog.tags gEnv mX strm dw) {la : Nat}
    (hla : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some la)
    (hcont : ∀ hsize vals m_h2 m_sl hblk0 hblk1 hblk2,
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 la)) →
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      mX.blocks dw.headBid = some hblk0 →
      m_h2.blocks dw.headBid = some hblk2 →
      m_h2.blocks dw.stBid = mX.blocks dw.stBid →
      MemMutRange mX m_h2 dw.headBid 0 (2 * hsize) →
      BlockWrittenAt hblk0 hblk1 (Int64.ofNat (2 * (hsize - 1))) (Mem.encodeInt .u16 0#16) →
      BlockWrittenAt hblk1 hblk2 0 (List.replicate (2 * (hsize - 1)) (.byte 0)) →
      (∀ i < hsize, Sem.readVal prog.tags m_h2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) →
      StructAt prog.tags m_h2 dw.stBid 0 internalStateSchema true vals →
      SymHeap1B prog.tags m_h2 os m_sl os dw.stBid 0 internalStateSchema
        (vals.set "slid" (.int .i32 0)) ["slid"] →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
        { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)],
          stack := [], mem := m_sl, os := os } (r0 :: rtail)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)],
        stack := [], mem := mX, os := os }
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
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsize, wmask, winSize, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, ⟨insH, hbits, hsize, hmask, hshift, hblk, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, ghd, ghb, ghk, ghp, ghsz, ghal, ghba, ghv⟩, _⟩, _⟩ := hdw.1
  have hne_sh : dw.stBid ≠ dw.headBid := fun e => by
    have := hdw.1.1; simp [DeflateWitness.ownedList, e] at this
  have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  have hhs_rf := dm_rf_u32 (fd := dmFd "hash_size") hok_d rfl rfl rfl g3
  have hsA2 := (hsA.withField (fld := "head") (fd := dmFd "head") rfl
    (readVal_of_readField?_schema hok_d rfl rfl ghd)).withField (fld := "hash_size") (fd := dmFd "hash_size") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hhs_rf)
  have hla_rf := dm_rf_u32 (fd := dmFd "lookahead") hok_d rfl rfl rfl hla
  have hsA3 := hsA2.withField (fld := "lookahead") (fd := dmFd "lookahead") rfl
    (readVal_of_readField?_schema hok_d rfl rfl hla_rf)
  have hb16 : hsize ≤ 65536 := by rw [g8]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) g7) (by decide)
  have hb256 : 256 ≤ hsize := by rw [g8]; exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) g6)
  refine dm_clear_hash_vc h userExt hctr_ms hok_d (SymHeap1B.init hsA3) hne_sh ⟨hb256, hb16⟩
    (by simp only [IntKind.bits]; omega) ghb ghp ghsz ghba (by vc_field_vals_tac) (by vc_field_vals_tac) ?_
  intro m_h2 m_sl hblk1 hblk2 hm1 hmb2 hst2 hmut_hd hwa1 hwa2 hzero hs_h2 shb
  exact hcont hsize _ m_h2 m_sl hblk hblk1 hblk2 (by vc_field_vals_tac) g3 ghb hmb2 hst2 hmut_hd hwa1 hwa2 hzero hs_h2 shb


set_option hygiene false in
local macro "dm_shb_step " shb:ident " , " fld:term : tactic => `(tactic| (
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

set_option maxHeartbeats 20000000 in
/-- `if (s->lookahead == 0) { s->strstart = 0; s->block_start = 0L; s->insert = 0; }` after `CLEAR_HASH`. -/
theorem dm_look_reset_vc {prog : Prog} {m_h2 m_sl : Mem} {os : OSState} {gEnv : Env}
    {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val} {st : BlockId}
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost} {vals : FieldVals} {mv : List String} {la : BitVec IntKind.u32.bits}
    (shb : SymHeap1B prog.tags m_h2 os m_sl os st 0 internalStateSchema vals mv)
    (hla : vals "lookahead" = some (.int .u32 la))
    (hsl : vals "slid" = some (.int .i32 0))
    (hk0 : la.toNat = 0 → ∀ m3 vals', SymHeap1B prog.tags m_h2 os m3 os st 0 internalStateSchema vals'
      ("insert" :: "block_start" :: "strstart" :: mv) →
      readIntField? prog.tags m3 (.ptr st 0) "internal_state" "slid" = some 0 →
      readNatField? prog.tags m3 (.ptr st 0) "internal_state" "strstart" = some 0 →
      readIntField? prog.tags m3 (.ptr st 0) "internal_state" "block_start" = some 0 →
      readNatField? prog.tags m3 (.ptr st 0) "internal_state" "insert" = some 0 →
      k.normal { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m3, os := os })
    (hk1 : la.toNat ≠ 0 → k.normal { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m_sl, os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m_sl, os := os }
      [.ifStmt (.binary .eq (.arrow (.var "s") "lookahead") (.lit 0))
        (.block [.expr (.assign .eq (.arrow (.var "s") "strstart") (.lit 0)),
          .expr (.assign .eq (.arrow (.var "s") "block_start") (.lit 0 .i64 .L)),
          .expr (.assign .eq (.arrow (.var "s") "insert") (.lit 0))]) none] := by
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt rfl (by decide) (by decide) rfl rfl shb.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) (by exact hla) ?_
  rw [vcExprR_lit_mk]
  refine dm_equ (c := 0) (by decide) (by decide) ?_
  by_cases h0 : la.toNat = 0
  · simp only [h0, ↓reduceIte, vcBranch, vcTruthy, dm_one', dm_zero', not_true_eq_false, false_implies, and_true,
      true_and, not_false_eq_true, true_implies]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb
    (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
    dm_shb_step shb , "strstart"
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb
    (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
    dm_shb_step shb , "block_start"
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb
    (try unfold vcExprR); (try dsimp only [Sem.ofIntCast])
    dm_shb_step shb , "insert"
    dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    have hrd : ∀ f v, internalStateSchema.field? f = some (dmFd f) →
        (((vals.set "strstart" (.int .u32 (BitVec.ofInt 32 0))).set "block_start"
          (.int .i64 (BitVec.ofInt 64 0))).set "insert" (.int .u32 (BitVec.ofInt 32 0))) f = some v →
        readField? prog.tags m_cur (.ptr st 0) "internal_state" f = some v := fun f v hf hv =>
      structAt_readField?_eq shb.sh.sAt rfl hf hv
    refine hk0 h0 _ _ shb ?_ ?_ ?_ ?_
    · (try simp only [Nat.sub_self, List.take_nil, List.map_nil, freeStack_nil]); unfold readIntField?; rw [hrd "slid" (.int .i32 0) rfl (by simp [FieldVals.set, hsl])]; rfl
    · (try simp only [Nat.sub_self, List.take_nil, List.map_nil, freeStack_nil]); unfold readNatField?; rw [hrd "strstart" (.int .u32 (BitVec.ofInt 32 0)) rfl (by simp [FieldVals.set])]; rfl
    · (try simp only [Nat.sub_self, List.take_nil, List.map_nil, freeStack_nil]); unfold readIntField?; rw [hrd "block_start" (.int .i64 (BitVec.ofInt 64 0)) rfl (by simp [FieldVals.set])]; rfl
    · (try simp only [Nat.sub_self, List.take_nil, List.map_nil, freeStack_nil]); unfold readNatField?; rw [hrd "insert" (.int .u32 (BitVec.ofInt 32 0)) rfl (by simp [FieldVals.set])]; rfl
  · simp only [h0, ↓reduceIte, vcBranch, vcTruthy, dm_one', dm_zero', not_true_eq_false, false_implies, and_true,
      true_and, not_false_eq_true, true_implies]
    exact hk1 h0


/-- What `CLEAR_HASH(s); if (s->lookahead == 0) { … }` leaves, from the memory `mX` before it. -/
def DMCHOut (tags : TypeEnv) (mX m4 : Mem) (os : OSState) (dw : DeflateWitness) : Prop :=
  ∃ hsize m_h2 vals W,
    readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize ∧
    m_h2.blocks dw.stBid = mX.blocks dw.stBid ∧ MemMutRange mX m_h2 dw.headBid 0 (2 * hsize) ∧
    (∀ i < hsize, Sem.readVal tags m_h2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) ∧
    SymHeap1B tags m_h2 os m4 os dw.stBid 0 internalStateSchema vals W ∧
    readIntField? tags m4 (.ptr dw.stBid 0) "internal_state" "slid" = some 0 ∧
    ((W = ["insert", "block_start", "strstart", "slid"] ∧
      readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 ∧
      readNatField? tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some 0 ∧
      readIntField? tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" = some 0 ∧
      readNatField? tags m4 (.ptr dw.stBid 0) "internal_state" "insert" = some 0) ∨
     (W = ["slid"] ∧ ∀ la, readNatField? tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some la → la ≠ 0))

/-- The `flush == Z_FULL_FLUSH` then-block `{ CLEAR_HASH(s); if (s->lookahead == 0) { … } }`: no UB; the
continuation gets the cleared head table and the final state cell. -/
theorem dm_full_flush_vc {prog : Prog} {gEnv : Env} {m0 mX : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {flush lfv : BitVec IntKind.i32.bits} {bsv : Val}
    {contracts : ContractEnv} {dw : DeflateWitness} {strm : Val} {retTy : CTy} {k : ContPost} {la : Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_ms : contracts "memset" = some (memsetSpec (cfg := zlibPointerConfig) h.prog_fns_memset (zlibExt_memset_iff_dw userExt)).toCallContract)
    (hdw : DeflateStateInv prog.tags gEnv mX strm dw)
    (hla : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "lookahead" = some la)
    (hk : ∀ m3, DMCHOut prog.tags mX m3 os dw →
      k.normal { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := m3, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv retTy k
      { regs := [("bstate", bsv, CTy.typedef "block_state" (CTy.int IntKind.u32)),
     ("s", .ptr dw.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
     ("old_flush", .int .i32 lfv, CTy.int IntKind.i32), ("flush", .int .i32 flush, CTy.int IntKind.i32),
     ("strm", .ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)], stack := [], mem := mX, os := os }
      (.block [(.doWhileLoop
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
        (fun s0 n s1 => s1 = s0 ∧ n = 0) (fun _ => 0)),
        .ifStmt (.binary .eq (.arrow (.var "s") "lookahead") (.lit 0))
          (.block [.expr (.assign .eq (.arrow (.var "s") "strstart") (.lit 0)),
            .expr (.assign .eq (.arrow (.var "s") "block_start") (.lit 0 .i64 .L)),
            .expr (.assign .eq (.arrow (.var "s") "insert") (.lit 0))]) none]) := by
  rw [vcStmtGen_block_cons_mk' (by decide)]
  refine dm_clear_hash_inv h userExt hctr_ms hdw hla ?_
  intro hsize vals m_h2 m_sl hblk0 hblk1 hblk2 hlv hhs _ _ hst2 hmut _ _ hzero _ shb
  have hb := BitVec.isLt (BitVec.ofNat 32 la)
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hla32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hla
  have hsl0 : readIntField? prog.tags m_sl (.ptr dw.stBid 0) "internal_state" "slid" = some 0 := by
    unfold readIntField?
    rw [structAt_readField?_eq shb.sh.sAt rfl (fd := dmFd "slid") rfl (FieldVals.set_self _ _ _)]; rfl
  refine dm_look_reset_vc shb (by vc_field_vals_tac) (by simp [FieldVals.set])
    (fun h0 m3 vals' shb3 r1 r2 r3 r4 => ?_) (fun h0 => ?_)
  · dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    have hl0 : la = 0 := by
      have hlt : la < 2 ^ 32 := hla32
      have h0' : la % 2 ^ 32 = 0 := by simpa using h0
      exact (Nat.mod_eq_of_lt hlt).symm.trans h0'
    subst hl0
    exact hk m3 ⟨hsize, m_h2, vals', _, hhs, hst2, hmut, hzero, shb3, r1, Or.inl ⟨rfl, hla, r2, r3, r4⟩⟩
  · dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    refine hk m_sl ⟨hsize, m_h2, _, _, hhs, hst2, hmut, hzero, shb, hsl0, Or.inr ⟨rfl, fun la' hla' => ?_⟩⟩
    rw [hla] at hla'; injection hla' with e; subst e
    intro hz; apply h0; subst hz; rfl

end Zlib.Proof

import Zlib.Proof.Infback.Ctx
import Zlib.Proof.Inffast.Frozen

/-!
# Strengthened `inflate_fast` Call Spec for `inflateBack` (`Zlib.Proof.InfbackFast`)

Establishes `infbackInflateFastSpec`, strengthening `inffastFrozenSpecs.inflate_fast` with
`hold' < 2 ^ bits'` (`leave:` executes `hold &= (1U << bits) - 1; state->hold = hold; state->bits = bits;`),
reusing the verified prologue, block-42, and main fast-loop VCs from `Zlib.Proof.Inffast*`.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast Zlib.Proof

private def infbackFastTailAnn (prog : Prog) : List AnnStmt :=
  [inffastBlock42Ann prog, inffastLoopFBAnn prog, AnnStmt.ofCStmt inffastLeaveLabelStmt] ++
    inffastLeaveAnn

private def infbackFastAnn (prog : Prog) : AnnStmt :=
  .block (inffastPrologueAnn ++ infbackFastTailAnn prog)

private theorem infbackFastAnn_erase (prog : Prog) :
    (infbackFastAnn prog).erase = inffastTU_fn_inflate_fast.body := by
  have hbody : inffastTU_fn_inflate_fast.body = .block inffastBodyStmts := rfl
  have htake : inffastPrologueStmts = inffastBodyStmts.take 42 := rfl
  have happ : ∀ xs ys : List AnnStmt,
      AnnStmt.eraseList (xs ++ ys) = AnnStmt.eraseList xs ++ AnnStmt.eraseList ys := by
    intro xs ys; induction xs with
    | nil => rfl
    | cons x xs ih => simp [AnnStmt.eraseList, ih]
  rw [hbody, infbackFastAnn, AnnStmt.erase_block, happ, inffastPrologueAnn_erase, htake]
  have htail : AnnStmt.eraseList (infbackFastTailAnn prog) =
      [inffastBlock42Stmt, inffastLoopFBStmt, inffastLeaveLabelStmt] ++ inffastLeaveStmts := rfl
  rw [htail, ← inffastBodyStmts_drop42_eq, List.take_append_drop]

private theorem inffast_fn_regs_eq_ib (ctx : InffastCtx) :
    List.map (fun x => (x.fst.name, x.snd, x.fst.ty))
      (inffastTU_fn_inflate_fast.params.zip
        (List.take inffastTU_fn_inflate_fast.params.length
          [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start])).reverse =
    [("start", Val.int IntKind.u32 ctx.start, CTy.int IntKind.u32),
      ("strm", Val.ptr ctx.sb ctx.soff,
        CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] :=
  rfl

private theorem inflate_fast_leave_writeback_vc {ctx : InffastCtx} {rv4 : InffastRegs} {m : Mem} {os : OSState}
    {inPos' outPos bits' hold' mode : Nat} {strmVals stateVals : FieldVals}
    {contracts : ContractEnv} {k : ContPost}
    (hm4 : InffastMut ctx rv4 m os inPos' outPos bits' hold' mode strmVals stateVals true false)
    (hbits'_lt8 : bits' < 8) (hlt_hold_pow : hold' < 2 ^ bits')
    (hk : ∀ m' os',
      InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mInit ctx.osInit
        [.ptr ctx.sb ctx.soff, .int .u32 ctx.start] .void m' os' →
      k.onReturn .void m' os') :
    vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.prog.globalEnv .void k
      { regs := rv4.toEnv, stack := [], mem := m, os := os } (inffastLeaveAnn.drop 4) := by
  have hstrm4 := hm4.hstrm
  have hrv4_strm : rv4.toEnv.lookup "strm" = some (.ptr ctx.sb ctx.soff, Zlib.Proof.strmParamTy) := by
    rw [InffastRegs.lookup_strm, hm4.hrv_strm]
  have hrv4_state : rv4.toEnv.lookup "state" = some (.ptr ctx.stBid 0, Zlib.Proof.infStatePtrTy) := by
    rw [InffastRegs.lookup_state, hm4.hrv_state]
  rw [inffastLeaveAnn_eq]
  dsimp only [List.drop]
  -- [49] strm->next_in = in;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_arrow_write
  vc_unfold_to_loop
  simp only [InffastRegs.lookup_in, hm4.hrv_in]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m1 _ hstrm1 hmut1 => ?_⟩
  have hm5 := hm4.of_writeStrm (fld := "next_in") rfl (by decide) (Or.inl (by decide)) hstrm1 hmut1 hm4.hmsg_ok.1
  clear hstrm4
  -- [50] strm->next_out = out;
  vc_arrow_write
  vc_unfold_to_loop
  simp only [InffastRegs.lookup_out, hm4.hrv_out]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m2 _ hstrm2 hmut2 => ?_⟩
  have hm6 := hm5.of_writeStrm (fld := "next_out") rfl (by decide) (Or.inr (by decide)) hstrm2 hmut2 hm5.hmsg_ok.1
  clear hstrm1
  -- [51] strm->avail_in = ...;
  vc_arrow_write
  refine availInExpr_vc (mv := []) (mh := []) hm6 (by decide) (by decide) ?_
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, fun m3 _ hstrm3 hmut3 => ?_⟩
  have hm7 := hm6.of_writeStrm (fld := "avail_in") rfl (by decide) (Or.inl (by decide)) hstrm3 hmut3 hm6.hmsg_ok.1
  clear hstrm2
  -- [52] strm->avail_out = ...;
  vc_arrow_write
  refine availOutExpr_vc (mv := []) (mh := []) hm7 (by decide) (by decide) ?_
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, fun m4 _ hstrm4' hmut4 => ?_⟩
  have hm8 := hm7.of_writeStrm (fld := "avail_out") rfl (by decide) (Or.inr (by decide)) hstrm4' hmut4 hm7.hmsg_ok.1
  clear hstrm3
  have hstate8 := hm8.hstate
  -- [53] state->hold = hold;
  vc_arrow_write
  vc_unfold_to_loop
  simp only [InffastRegs.lookup_hold, hm4.hrv_hold rfl]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, fun m5 _ hstate5 hmut5 => ?_⟩
  have hm9 := hm8.of_writeState (fld := "hold") rfl (by decide) (Or.inr (by decide)) hstate5 hmut5
    hm8.hmode hm8.hmsg_ok hm8.hstate_mode
  clear hstate8
  -- [54] state->bits = bits;
  vc_arrow_write
  vc_unfold_to_loop
  simp only [InffastRegs.lookup_bits, hm4.hrv_bits]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, fun m6 _ hstate6 hmut6 => ?_⟩
  have hm10 := hm9.of_writeState (fld := "bits") rfl (by decide) (Or.inr (by decide)) hstate6 hmut6
    hm9.hmode hm9.hmsg_ok hm9.hstate_mode
  -- [55] return;
  vc_unfold
  have hcast32 : ∀ bv : BitVec 32, Sem.ofIntCast IntKind.u32 (valIntNum IntKind.u32 bv) = .int .u32 bv := by
    intro bv; simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  have hhold_fv : ((stateVals.set "hold" (.int .u64 (BitVec.ofNat IntKind.u64.bits hold'))).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits bits'))) "hold" =
      some (.int .u64 (BitVec.ofNat 64 hold')) := by
    simp [FieldVals.set, IntKind.bits]
  have hbits_fv : ((stateVals.set "hold" (.int .u64 (BitVec.ofNat IntKind.u64.bits hold'))).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits bits'))) "bits" =
      some (.int .u32 (BitVec.ofNat 32 bits')) := by
    simp [FieldVals.set, IntKind.bits]
  have hpost_loc : InflateFastLocalPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mInit ctx.osInit
      [.ptr ctx.sb ctx.soff, .int .u32 ctx.start] .void m6 os := by
    refine hm10.to_post hbits'_lt8 ?_ ?_ ?_ ?_ hhold_fv hbits_fv <;>
      (try simp only [FieldVals.set, hcast32]) <;> rfl
  have hbits_rd : readNatField? ctx.prog.tags m6 (.ptr ctx.stBid 0) "inflate_state" "bits" = some bits' :=
    hm10.hstate.readNatField?_u32 (hv := hbits_fv)
      (hn := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega : bits' < 2 ^ 32))
  have hhold_rd : readNatField? ctx.prog.tags m6 (.ptr ctx.stBid 0) "inflate_state" "hold" = some hold' :=
    hm10.hstate.readNatField?_u64 (hv := hhold_fv)
      (hn := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hm4.hhold_bound)
  refine hk m6 os ⟨hpost_loc, fun strmPtr _ stPtr hargs hst_f => ?_⟩
  injection hargs with hs _
  rw [← hs, ctx.hstrm0_state] at hst_f
  injection hst_f with hsp
  rw [← hsp]
  exact ⟨bits', hold', hbits_rd, hhold_rd, hlt_hold_pow⟩

private theorem inflate_fast_leave_hold_vc {ctx : InffastCtx} {rv : InffastRegs} {m : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {contracts : ContractEnv} {k : ContPost}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals true false)
    (hk : ∀ m' os',
      InfbackFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mInit ctx.osInit
        [.ptr ctx.sb ctx.soff, .int .u32 ctx.start] .void m' os' →
      k.onReturn .void m' os') :
    vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.prog.globalEnv .void k
      { regs := rv.toEnv, stack := [], mem := m, os := os } inffastLeaveAnn := by
  have hbits_lt32 := hm.hbits_bound; simp only [Bool.false_eq_true, ↓reduceIte] at hbits_lt32
  have hin_b := hm.hin_bounds
  have hin0_nonneg := ctx.hinOff0_nonneg
  have hbits0 := ctx.hbits0
  have hcon := hm.hconserve; simp only [↓reduceIte] at hcon
  let len' := bits / 8
  let inPos' := inPos - len'
  let bits' := bits % 8
  let hold' := hold % (2 ^ bits')
  have hlen_lt4 : len' < 4 := by dsimp [len']; omega
  have hbits'_lt8 : bits' < 8 := Nat.mod_lt _ (by omega)
  have hinPos'_ge : ctx.inOff0.toInt.toNat ≤ inPos' := by
    have hmod : bits = 8 * (bits / 8) + bits % 8 := (Nat.div_add_mod bits 8).symm
    omega
  have hinPos'_le : inPos' ≤ ctx.inCap := by omega
  have hlt_hold_pow : hold' < 2 ^ bits' := Nat.mod_lt hold (Nat.pow_pos (by omega))
  have hhold'_lt : hold' < 2 ^ 64 := by
    have hpow : 2 ^ bits' ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [inffastLeaveAnn_eq]
  vc_unfold
  -- [45] len = bits >> 3;
  simp only [InffastRegs.lookup_len]
  vc_unfold
  simp only [InffastRegs.lookup_bits, hm.hrv_bits]
  vc_unfold
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hinCap_lt63 : (ctx.inCap : Int) < 2 ^ 63 := by
    rcases hm.hin_buf with ⟨blk_i, _, _, _, _⟩
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have h3 : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := rfl
  have hshr3_bv : (BitVec.ofNat IntKind.u32.bits bits >>> (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat) =
      BitVec.ofNat IntKind.u32.bits len' := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hbits_nat, h3, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      hu32_bits, Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨⟨by rw [h3]; omega, by rw [h3]; omega⟩, ?_⟩
  rw [hshr3_bv]
  simp only [InffastRegs.lookup_len]
  vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro bv' rfl
  simp only [InffastRegs.set_len]
  -- [46] in -= len;
  vc_unfold
  simp only [InffastRegs.lookup_in, hm.hrv_in]
  vc_unfold
  simp only [InffastRegs.lookup_len]
  vc_unfold
  simp only [InffastRegs.lookup_in]
  vc_unfold
  have hln_32 : (BitVec.ofNat IntKind.u32.bits len').toNat = len' := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have hin_sub := hm.hin_buf.evalPtrSub_nat (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
    (el := .const_ (.int .u8)) (pos := inPos) (k := len')
    (int64_ofNat_toInt (by omega)) (by omega) (by omega) (by rw [CTy.unqual]; rfl)
  rw [vcBinary_ptr_sub_int]
  dsimp only [Sem.applyBinary, u8ConstPtrTy, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hin_sub' : Sem.evalPtrAdd zlibPointerConfig ctx.prog.tags m (.ptr ctx.ib (Int64.ofNat inPos))
      (.const_ (.int .u8)) (-(BitVec.ofNat IntKind.u32.bits len').toNat : Int) =
      some (.ptr ctx.ib (Int64.ofNat inPos')) := by
    rw [hln_32]
    have hof : Int64.ofInt ((Int64.ofNat inPos).toInt - (len' : Int)) = Int64.ofNat inPos' := by
      apply int64_eq_of_toInt_eq
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by omega),
        int64_ofNat_toInt (by omega)]
      omega
    rw [hof] at hin_sub
    exact hin_sub
  rw [hin_sub']
  dsimp only [Option.map_some]
  vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  rintro off' rfl
  simp only [InffastRegs.set_in]
  -- [47] bits -= len << 3;
  vc_unfold
  simp only [InffastRegs.lookup_bits, hm.hrv_bits]
  vc_unfold
  simp only [InffastRegs.lookup_len]
  vc_unfold
  have hshl3_bv : (BitVec.ofNat IntKind.u32.bits len' <<< (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat) =
      BitVec.ofNat IntKind.u32.bits (len' * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hln_32, h3, Nat.shiftLeft_eq, BitVec.toNat_ofNat, hu32_bits]
    rfl
  refine ⟨⟨by rw [h3]; omega, by rw [h3]; omega⟩, ?_⟩
  rw [hshl3_bv]
  vc_unfold
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  vc_unfold
  have hsub_bv : BitVec.ofNat IntKind.u32.bits bits - BitVec.ofNat IntKind.u32.bits (len' * 8) =
      BitVec.ofNat IntKind.u32.bits bits' := by
    apply BitVec.eq_of_toNat_eq
    simp [bits', len', hu32_bits, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : len' * 8 < 2 ^ 32)]
    omega
  rw [hsub_bv]
  vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro bv' rfl
  simp only [InffastRegs.set_bits]
  -- [48] hold &= (1U << bits) - 1;
  vc_unfold
  simp only [InffastRegs.lookup_hold, hm.hrv_hold rfl]
  vc_unfold
  simp only [InffastRegs.lookup_bits]
  vc_unfold
  have hpow : 2 ^ bits' < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ bits' := Nat.one_le_pow _ _ (by omega)
  have hbits'_nat : (BitVec.ofNat IntKind.u32.bits bits').toNat = bits' := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have h1u_bv : ((BitVec.ofInt IntKind.u32.bits 1) <<< bits') =
      BitVec.ofNat IntKind.u32.bits (2 ^ bits') := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, hu32_bits]
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
  have hsub1_bv : BitVec.ofNat IntKind.u32.bits (2 ^ bits') -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (2 ^ bits' - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1_32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := rfl
    rw [BitVec.toNat_sub, h1_32, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (by omega : 2 ^ bits' - 1 < 2 ^ 32)]
    omega
  rw [hbits'_nat, Int.toNat_natCast]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [h1u_bv]
  vc_unfold
  rw [hsub1_bv]
  vc_unfold
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨(fun h => by cases h), ?_⟩
  rw [vcBinary_bitAnd_u64_u32]
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hand_bv : BitVec.ofNat IntKind.u64.bits hold &&&
      BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u32.bits (2 ^ bits' - 1)).toNat =
      BitVec.ofNat IntKind.u64.bits hold' := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, hu32_bits, hu64_bits, Nat.mod_eq_of_lt hm.hhold_bound,
      Nat.mod_eq_of_lt (by omega : 2 ^ bits' - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ bits' - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, hold', Nat.mod_eq_of_lt hhold'_lt]
  rw [hand_bv, vcCast_u64_u64]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [vcBindVal_int]
  rintro bv' rfl
  simp only [InffastRegs.set_hold]
  let rv4 := { { { { rv with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
      with inPtr := .ptr ctx.ib (Int64.ofNat inPos') }
      with bits := .int .u32 (BitVec.ofNat 32 bits') }
      with hold := .int .u64 (BitVec.ofNat 64 hold') }
  have hcon4 : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (ctx.inOff0.toInt : Int) - (ctx.bits0 : Int) + (if true = true then 1 else 0) := by
    simp only [↓reduceIte]
    have hmod : bits = 8 * (bits / 8) + bits % 8 := (Nat.div_add_mod bits 8).symm
    omega
  have hm4 : InffastMut ctx rv4 m os inPos' outPos bits' hold' mode strmVals stateVals true false :=
    ⟨hm.hm_next, hm.hos, hm.heff, ⟨hinPos'_ge, hinPos'_le⟩, hm.hout_bounds,
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hhold'_lt, hcon4,
      hm.hmode, hm.hmsg_ok, hm.hstrm, hm.hstrm_state,
      hm.hstate, hm.hstate_mode, hm.hstate_sane, hm.hin_buf, hm.hout_buf, hm.hback_win, hm.hwin_buf,
      hm.hrv_strm, hm.hrv_start, hm.hrv_state, rfl, hm.hrv_last, hm.hrv_out, hm.hrv_beg, hm.hrv_end,
      hm.hrv_wsize, hm.hrv_whave, hm.hrv_wnext, hm.hrv_window, hm.hrv_back, (fun _ => rfl),
      (fun h => by cases h), rfl, hm.hrv_lcode, hm.hrv_dcode, hm.hrv_lmask, hm.hrv_dmask,
      (fun h => by cases h), (fun h => by cases h), hm.hob_same⟩
  have hwb := inflate_fast_leave_writeback_vc (contracts := contracts) (k := k) hm4 hbits'_lt8 hlt_hold_pow hk
  rw [inffastLeaveAnn_eq] at hwb
  exact hwb

private theorem inflate_fast_vcFn_infback
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inffastCallSpecs h userExt) inffastTU_fn_inflate_fast
      (infbackFastAnn prog) (InflateFastPre prog gEnv m0 os0)
      (InfbackFastPost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  obtain ⟨ctx, init, hctx_prog, hctx_gEnv, hctx_m0, hctx_os0, hctx_mInit, hctx_osInit, hargs⟩ :=
    InffastCtx.of_pre hpre.1 h.prog_tags_eq hpre
  subst hargs
  suffices hmain : ∀ (prog' : Prog) (gEnv' : Env) (m0' : Mem) (os0' : OSState)
      (m' : Mem) (os' : OSState) (h' : InitLibzAllProps prog' gEnv' m0' os0'),
      ctx.prog = prog' → ctx.gEnv = gEnv' → ctx.m0 = m0' → ctx.os0 = os0' →
      ctx.mInit = m' → ctx.osInit = os' →
      vcStmt prog' zlibPointerConfig (inffastCallSpecs h' userExt)
        (prog'.fnStatics "inflate_fast" ++ prog'.globalEnv) CTy.void
        { normal := fun s' =>
            if CTy.void.isVoid = true then
              InfbackFastPost prog' gEnv' m0' os0' m' os'
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] Val.void s'.exitFn s'.os
            else
              InfbackFastPost prog' gEnv' m0' os0' m' os'
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] Val.undef s'.exitFn s'.os
          onBreak := fun _ => False
          onContinue := fun _ => False
          onReturn := fun rv m'' os'' =>
            InfbackFastPost prog' gEnv' m0' os0' m' os'
              [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] rv m'' os'' }
        { regs := List.map (fun x => (x.fst.name, x.snd, x.fst.ty))
            (inffastTU_fn_inflate_fast.params.zip
              (List.take inffastTU_fn_inflate_fast.params.length
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start])).reverse
          mem := m', os := os' }
        (infbackFastAnn prog') by
    exact hmain prog gEnv m0 os0 m os h hctx_prog hctx_gEnv hctx_m0 hctx_os0 hctx_mInit hctx_osInit
  intro prog' gEnv' m0' os0' m' os' h' hp hg hm0 hos0 hmI hosI
  cases hp; cases hg; cases hm0; cases hos0; cases hmI; cases hosI
  rw [h'.prog_fnStatics_inflate_fast, List.nil_append, h'.globalEnv_eq, vcStmt_eq_vcStmtGen]
  rw [inffast_fn_regs_eq_ib ctx]
  dsimp only [inffastTU_fn_inflate_fast, infbackFastAnn]
  obtain ⟨hd_p, tl_p, hpro_cons⟩ : ∃ hd tl, inffastPrologueAnn = hd :: tl := ⟨_, _, rfl⟩
  rw [hpro_cons, List.cons_append, vcStmtGen_block_cons_mk, ← List.cons_append, ← hpro_cons]
  simp only [infbackFastTailAnn, List.cons_append, List.length,
    show CTy.void.isVoid = true from rfl, ↓reduceIte]
  refine inflate_fast_prologue_vc init ?_
  obtain ⟨hd_l, tl_l, hl_eq⟩ : ∃ hd tl, inffastLeaveAnn = hd :: tl := ⟨_, _, rfl⟩
  intro rv hm_pro
  rw [vcStmtListGen_cons_mk]
  rw [show (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
      CTy → ContPost → SymState → AnnStmt → Prop) =
    vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
    congrArg (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
  refine inffastBlock42_vc h' userExt init hm_pro ?_ ?_
  · intro rv1 m1 inPos1 outPos1 bits1 hold1 mode1 strmVals1 stateVals1 hm1
    have hfind : AnnStmt.findGotoAnnList "leave"
        (inffastLoopFBAnn ctx.prog :: AnnStmt.ofCStmt inffastLeaveLabelStmt :: inffastLeaveAnn) =
        some (AnnStmt.nop, [.stmts inffastLeaveAnn]) := rfl
    dsimp only
    rw [List.nil_append, hfind]
    dsimp only
    rw [vcStmtGen_nop_mk]
    have hk_fr : ∀ (c : ContPost) (s1 : SymState),
        (vcFramesCont true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv
          CTy.void c s1 [.stmts inffastLeaveAnn]).normal s1 =
        vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv
          CTy.void c s1 inffastLeaveAnn := fun _ _ => by
      rw [hl_eq]
      simp only [vcFramesCont, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [hk_fr]
    rw [show (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → List AnnStmt → Prop) =
      vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    exact inflate_fast_leave_hold_vc hm1 fun _ _ hp => hp
  · intro rv1 m1 inPos1 outPos1 bits1 hold1 strmVals1 stateVals1 madeProg1 hm1 hmut1 hin1 hout1
    dsimp only
    rw [vcStmtListGen_cons_mk]
    rw [show (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → AnnStmt → Prop) =
      vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    refine inflate_fast_loop_fb_vc h' userExt ctx init rfl hm1 hmut1 hin1 hout1 ?_
    intro rv_d m_d inPos_d outPos_d bits_d hold_d mode_d strmVals_d stateVals_d hm_d
    dsimp only
    rw [hl_eq, List.nil_append, vcStmtListGen_cons_mk]
    have hlbl : AnnStmt.ofCStmt inffastLeaveLabelStmt = AnnStmt.labelStmt "leave" AnnStmt.nop := rfl
    rw [hlbl, vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk, ← hl_eq]
    rw [show (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → List AnnStmt → Prop) =
      vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    exact inflate_fast_leave_hold_vc hm_d fun _ _ hp => hp

private theorem InfbackFastPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : InfbackFastPost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    InfbackFastPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  refine ⟨InflateFastLocalPost_ext hle hblks hp.1, fun strmPtr start stPtr hargs hst_f => ?_⟩
  obtain ⟨bits', hold', hb1, hh1, hlt⟩ := hp.2 strmPtr start stPtr hargs hst_f
  cases stPtr with
  | ptr sb so =>
    exact ⟨bits', hold',
      (readNatField?_congr_block prog.tags (hblks sb)).trans hb1,
      (readNatField?_congr_block prog.tags (hblks sb)).trans hh1, hlt⟩
  | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ =>
    simp [readNatField?, readField?] at hb1

private theorem InfbackFastPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : C99.Proof.VCGen.StackSlotExt bs m_clean m)
    (hpre : InflateFastPre prog gEnv m0 os0 m_clean os args)
    (hpost : InfbackFastPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
  InflateFastLocalPost_stack hslot hpre hpost.1

private theorem InfbackFastPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : C99.Proof.VCGen.StackSlotExt bs m_clean m)
    (hpre : InflateFastPre prog gEnv m0 os0 m_clean os args)
    (hpost : InfbackFastPost prog gEnv m0 os0 m os args rv m_after os') :
    InfbackFastPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨InflateFastLocalPost_drop hslot hpre hpost.1, fun strmPtr start stPtr hargs hst_c => ?_⟩
  rcases hpre with ⟨_, strmPtr0, start0, _, _, _, stPtr0, _, _, _, stBid0,
    hargs0, htc0, hst_f0, rfl, _, _, _, _, _, _, _, _, _, _, _, hmode_f0, _⟩
  have hargs_eq := hargs0.symm.trans hargs
  injection hargs_eq with h1 _; subst h1
  rcases htc0 with ⟨sb0, soff0, sblk0, rfl, hsblk0, _⟩
  have hsb_nb : sb0 ∉ bs := hslot.not_mem_of_some hsblk0
  rw [hst_f0] at hst_c; injection hst_c with hsp; subst hsp
  have hst_m : readField? prog.tags m (.ptr sb0 soff0) "z_stream_s" "state" = some (.ptr stBid0 0) :=
    (readField?_congr_block prog.tags (hslot.agree sb0 hsb_nb)).trans hst_f0
  have hst_nb : stBid0 ∉ bs := by
    unfold readNatField? readField? Sem.readVal at hmode_f0
    cases hfl : fieldLayout? prog.tags (.structTy "inflate_state") "mode" with
    | none => simp [hfl] at hmode_f0
    | some pf =>
      simp only [hfl, bind, Option.bind] at hmode_f0
      cases hb : m_clean.blocks stBid0 with
      | none =>
        cases hq : pf.2.unqual <;>
          simp [hq, CTy.unqual, CTy.intKind?, hb, Mem.readBytes] at hmode_f0
      | some blk => exact hslot.not_mem_of_some hb
  obtain ⟨bits', hold', hb_a, hh_a, hlt⟩ := hpost.2 _ start (.ptr stBid0 0) hargs hst_m
  exact ⟨bits', hold',
    (readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hst_nb)).trans hb_a,
    (readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem m_after bs hst_nb)).trans hh_a,
    hlt⟩

/-- Strengthened `FrozenCallSpec` for `inflate_fast` establishing `InfbackFastPost` (`hold' < 2 ^ bits'`). -/
noncomputable def infbackInflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0) (InfbackFastPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (inffastCallSpecs h userExt)
    inffastTU_fn_inflate_fast (infbackFastAnn prog)
    (InflateFastPre prog gEnv m0 os0) (InfbackFastPost prog gEnv m0 os0)
    h.prog_fns_inflate_fast (infbackFastAnn_erase prog)
    (fun p hp => by
      simp only [inffastTU_fn_inflate_fast, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1.1⟩)
    InfbackFastPost_ext
    InflateFastPre_mono
    InfbackFastPost_stack
    InfbackFastPost_drop
    (inflate_fast_vcFn_infback h userExt)

end Zlib.Proof.Infback

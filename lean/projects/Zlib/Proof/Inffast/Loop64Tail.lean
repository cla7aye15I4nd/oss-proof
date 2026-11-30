import Zlib.Proof.Inffast.Loop64Head

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

theorem inffast_loop64_afterBody_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {k : ContPost} {s0 : SymState} (b : Loop64Base prog s0)
    {m' : Mem} {rv' : InffastRegs} {inPos' outPos' bits' hold8' meas0 : Nat}
    (_hm_next' : s0.mem.nextBlock ≤ m'.nextBlock)
    (heff' : LocalEffect s0.mem m' s0.os s0.os
      (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hmut_ob' : MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb' : CursorBuf m' b.ob b.begPos outPos' b.outCap)
    (hout_ge' : b.outOff0.toInt.toNat ≤ outPos') (hout_le' : outPos' ≤ b.outCap)
    (hbits'_ge8 : 8 ≤ bits') (hbits'_lt64 : bits' < 64) (hhold8'_lt : hold8' < 2 ^ 64)
    (hin_cap' : inPos' - bits' / 8 ≤ b.inCap - 6)
    (hin_le' : inPos' ≤ b.inCap)
    (hconserve' : 8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1)
    (hrv'_agree : Loop64RegsAgree b rv' inPos' outPos' bits' hold8')
    (hmeas_lt : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0)
    (hob' : outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob)
    (hk_done : ∀ s, Loop64Done prog s0 s → k.normal s) :
    vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      { regs := rv'.toEnv, stack := [], mem := m', os := s0.os } [] [] inffastLoop64Cond
      fun vc _ s3 _ _ =>
        vcBranch vc (inffastLoop64Meas s3 < meas0 ∧ Loop64Inv prog s0 (inffastLoop64Meas s3) s3)
          (k.normal s3) := by
  have hin_lo' : b.inOff0.toInt.toNat ≤ inPos' := by have := b.hbits0; omega
  have hin_buf' : ROByteBuf m' b.ib b.inOff0.toInt.toNat b.inCap :=
    ROByteBuf.of_memMut_ne b.hin0_buf hmut_ob' b.hib_ob
  rcases hrv'_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  have hrv'_agree' : Loop64RegsAgree b rv' inPos' outPos' bits' hold8' :=
    ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
  have h275_le : 275 ≤ b.outCap := by have := b.hout_275; omega
  have hinPos'_64 : (Int64.ofNat inPos').toInt = inPos' := by
    have := b.hinCap_lt63; exact int64_ofNat_toInt (by omega)
  have hlast8_64 : (Int64.ofNat (b.inCap - 16)).toInt = (b.inCap - 16 : Nat) := by
    have := b.hinCap_lt63; exact int64_ofNat_toInt (by omega)
  have houtPos'_64 : (Int64.ofNat outPos').toInt = outPos' := by
    have := b.houtCap_lt63; exact int64_ofNat_toInt (by omega)
  have hend8_64 : (Int64.ofNat (b.outCap - 275)).toInt = (b.outCap - 275 : Nat) := by
    have := b.houtCap_lt63; exact int64_ofNat_toInt (by omega)
  have hcmp_in : Sem.evalPtrCmp m' .le (.ptr b.ib (Int64.ofNat inPos'))
      (.ptr b.ib (Int64.ofNat (b.inCap - 16))) =
      some (.int .i32 (if decide (inPos' ≤ b.inCap - 16) then 1 else 0)) :=
    hin_buf'.evalPtrCmp_le hinPos'_64 hlast8_64 hin_le' (by omega)
  have hcmp_out : Sem.evalPtrCmp m' .le (.ptr b.ob (Int64.ofNat outPos'))
      (.ptr b.ob (Int64.ofNat (b.outCap - 275))) =
      some (.int .i32 (if decide (outPos' ≤ b.outCap - 275) then 1 else 0)) :=
    hcb'.evalPtrCmp_le houtPos'_64 hend8_64 hout_le' (by omega)
  dsimp only [inffastLoop64Cond]
  vc_unfold
  rw [InffastRegs.lookup_in, hrv_in]; vc_unfold
  rw [InffastRegs.lookup_last8, hrv_last8]; vc_unfold
  rw [vcBinary_ptr_ptr_le]; simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, ↓reduceIte]
  rw [hcmp_in]
  by_cases hin_ok : inPos' ≤ b.inCap - 16
  · simp only [hin_ok, decide_true, ↓reduceIte]; vc_unfold
    constructor
    · intro _
      rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
      rw [InffastRegs.lookup_end8, hrv_end8]; vc_unfold
      rw [vcBinary_ptr_ptr_le]; simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, ↓reduceIte]
      rw [hcmp_out]
      by_cases hout_ok : outPos' ≤ b.outCap - 275
      · simp only [hout_ok, decide_true, ↓reduceIte]; vc_unfold
        refine ⟨fun _ => ⟨fun _ => ⟨hmeas_lt, ⟨b, rv', inPos', outPos', bits', hold8', rfl, rfl, rfl,
          (inffastLoop64Meas_eq b hrv'_agree' hin_le' hbits'_lt64),
          hin_lo', hin_ok, hout_ge', hout_ok, hbits'_lt64, hhold8'_lt, by omega,
          hmut_ob', hcb', hrv'_agree', hob'⟩⟩,
          fun h0 => False.elim (h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0))⟩,
          fun h0 => False.elim (h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0))⟩
      · simp only [hout_ok, decide_false, Bool.false_eq_true, ↓reduceIte]; vc_unfold
        refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩⟩
        have hstrm' : StructAt prog.tags m' b.sb b.soff zStreamSchema true b.strmVals0 :=
          b.hstrm0.of_memMut_ne hmut_ob' b.hob_sb.symm
        have hstate' : StructAt prog.tags m' b.stBid 0 inflateStateSchema true b.stateVals0 :=
          b.hstate0.of_memMut_ne hmut_ob' b.hob_st.symm
        have hin_div_lo : b.inOff0.toInt.toNat + bits' / 8 ≤ inPos' := by
          have := b.hinOff0_nonneg; have := b.hbits0; have := Nat.div_add_mod bits' 8; omega
        exact hk_done { regs := rv'.toEnv, stack := [], mem := m', os := s0.os }
          ⟨b, rv', inPos', outPos', bits', hold8', 16200, b.strmVals0, b.stateVals0,
            rfl, rfl, rfl, hin_div_lo, hin_cap', hin_le', hout_ge', hout_le', hbits'_lt64, hhold8'_lt,
            hconserve', Or.inl rfl, ⟨(fun hbad => nomatch hbad), fun _ => hmut_ob'.2.1 b.sb b.hob_sb.symm⟩, heff', hstrm', b.hstrm0_state,
            hstate', b.hstate0_mode, b.hstate0_sane, hcb', hrv'_agree', (fun _ => hmut_ob'), hob'⟩
    · intro h0; exfalso; exact h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0)
  · simp only [hin_ok, decide_false, Bool.false_eq_true, ↓reduceIte]; vc_unfold
    have h0eq0 : ¬((0 : BitVec IntKind.i32.bits) ≠ 0) := by decide
    simp only [vcBranch, vcTruthy, h0eq0, not_false_eq_true, false_implies, true_implies, true_and]
    have hstrm' : StructAt prog.tags m' b.sb b.soff zStreamSchema true b.strmVals0 :=
      b.hstrm0.of_memMut_ne hmut_ob' b.hob_sb.symm
    have hstate' : StructAt prog.tags m' b.stBid 0 inflateStateSchema true b.stateVals0 :=
      b.hstate0.of_memMut_ne hmut_ob' b.hob_st.symm
    have hin_div_lo : b.inOff0.toInt.toNat + bits' / 8 ≤ inPos' := by
      have := b.hinOff0_nonneg; have := b.hbits0; have := Nat.div_add_mod bits' 8; omega
    exact hk_done { regs := rv'.toEnv, stack := [], mem := m', os := s0.os }
      ⟨b, rv', inPos', outPos', bits', hold8', 16200, b.strmVals0, b.stateVals0,
        rfl, rfl, rfl, hin_div_lo, hin_cap', hin_le', hout_ge', hout_le', hbits'_lt64, hhold8'_lt,
        hconserve', Or.inl rfl, ⟨(fun hbad => nomatch hbad), fun _ => hmut_ob'.2.1 b.sb b.hob_sb.symm⟩, heff', hstrm', b.hstrm0_state,
        hstate', b.hstate0_mode, b.hstate0_sane, hcb', hrv'_agree', (fun _ => hmut_ob'), hob'⟩

theorem inffast_loop64_after_fastlits_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_if : ContPost} {s0 : SymState} (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs} {inPos outPos bits hold8 idx : Nat} {hereOff : Int64}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hin_ge : b.inOff0.toInt.toNat ≤ inPos) (hin_le : inPos ≤ b.inCap - 9)
    (_hout_ge : b.outOff0.toInt.toNat ≤ outPos) (_hout_le : outPos ≤ b.outCap - 273)
    (hbits_ge : 26 ≤ bits) (hbits_lt : bits < 64) (_hhold8_lt : hold8 < 2 ^ 64)
    (_hidx_lt : idx < b.lcnt)
    (_hhereOff : hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat))
    (_hconserve : 8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1)
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hrv_here : rv.here = .ptr b.lcBid hereOff)
    (hk_norm : ∀ (m1 : Mem) (rv1 : InffastRegs) (inPos1 bits1 hold8_1 : Nat),
      MemUnchanged m m1 →
      s0.mem.nextBlock ≤ m1.nextBlock →
      MemMutRange s0.mem m1 b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m1 b.ob b.begPos outPos b.outCap →
      b.inOff0.toInt.toNat ≤ inPos1 → inPos1 ≤ b.inCap - 5 →
      56 ≤ bits1 → bits1 < 64 → hold8_1 < 2 ^ 64 →
      8 * (inPos1 : Int) - (bits1 : Int) = 8 * (inPos : Int) - (bits : Int) →
      Loop64RegsAgree b rv1 inPos1 outPos bits1 hold8_1 →
      rv1.here = .ptr b.lcBid hereOff →
      k_if.normal { regs := rv1.toEnv, stack := [], mem := m1, os := s0.os }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
      k_if { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (AnnStmt.ofCStmtList
        [ CStmt.expr (CExpr.assign .orEq (CExpr.var "hold8")
            (CExpr.binary .shl ((CExpr.var "load64").call [CExpr.var "in"]) (CExpr.var "bits"))),
          CStmt.expr (CExpr.assign .addEq (CExpr.var "in")
            (CExpr.binary .shr (CExpr.binary .sub (CExpr.lit 63) (CExpr.var "bits")).paren (CExpr.lit 3))),
          CStmt.expr (CExpr.assign .orEq (CExpr.var "bits") (CExpr.lit 56)) ] ++ []) := by
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  have hin_buf : ROByteBuf m b.ib b.inOff0.toInt.toNat b.inCap :=
    ROByteBuf.of_memMut_ne b.hin0_buf hmut_ob b.hib_ob
  have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
  have hin_fit : inPos + 8 ≤ b.inCap := by omega
  refine inffast_refill64_vc h userExt hin_buf hin_ge hin_fit hbits_lt hrv_in hrv_hold8 hrv_bits ?_
  intro hold8_1 m1; dsimp only; intro hm1_unch hhold8_1_lt
  let adv := (63 - bits) / 8
  let inPos1 := inPos + adv
  let bits1 := 56 + bits % 8
  have hadv_le : adv ≤ 4 := by dsimp [adv]; omega
  have hin1_le : inPos1 ≤ b.inCap - 5 := by omega
  have hbits1_ge : 56 ≤ bits1 := by dsimp [bits1]; omega
  have hbits1_lt : bits1 < 64 := by dsimp [bits1]; have := Nat.mod_lt bits (by decide : 0 < 8); omega
  have hcur_eq : 8 * (inPos1 : Int) - (bits1 : Int) = 8 * (inPos : Int) - (bits : Int) := by
    dsimp [inPos1, bits1, adv]
    have hmod := Nat.div_add_mod bits 8
    have h1 := refill64_bit_cursor_eq hbits_lt
    omega
  let rv1 : InffastRegs :=
    { { { rv with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8_1) }
        with inPtr := .ptr b.ib (Int64.ofNat inPos1) }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits1) }
  have hrv1_agree : Loop64RegsAgree b rv1 inPos1 outPos bits1 hold8_1 :=
    ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
  have hm1_next : s0.mem.nextBlock ≤ m1.nextBlock := Nat.le_trans hm_next hm1_unch.1
  have hmut1 : MemMutRange s0.mem m1 b.ob b.outOff0.toInt.toNat b.outCap :=
    hmut_ob.trans ⟨hm1_unch.1, fun b' _ => hm1_unch.2 b',
      fun blk hb => ⟨blk, (hm1_unch.2 _).trans hb, BlockMetaEq.refl blk, fun _ _ => rfl⟩⟩
  have hcb1 : CursorBuf m1 b.ob b.begPos outPos b.outCap :=
    hcb.blocks_eq (hm1_unch.2 _)
  rw [vcStmtListGen_nil_mk]
  exact hk_norm m1 rv1 inPos1 bits1 hold8_1 hm1_unch hm1_next hmut1 hcb1 (by omega) hin1_le
    hbits1_ge hbits1_lt hhold8_1_lt hcur_eq hrv1_agree hrv_here

theorem inffast_dolen8_entry_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_body : ContPost} {s0 : SymState} (b : Loop64Base prog s0)
    {m : Mem} {rv : InffastRegs} {inPos outPos bits hold8 idx : Nat} {hereOff : Int64}
    (hm_next : s0.mem.nextBlock ≤ m.nextBlock)
    (hmut_ob : MemMutRange s0.mem m b.ob b.outOff0.toInt.toNat b.outCap)
    (hcb : CursorBuf m b.ob b.begPos outPos b.outCap)
    (hin_ge : b.inOff0.toInt.toNat ≤ inPos) (hin_le : inPos ≤ b.inCap - 5)
    (hout_ge : b.outOff0.toInt.toNat ≤ outPos) (hout_le : outPos ≤ b.outCap - 273)
    (hbits_ge : (if idx < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits)
    (hbits_lt : bits < 64) (hhold8_lt : hold8 < 2 ^ 64)
    (hidx_lt : idx < b.lcnt)
    (hhereOff : hereOff.toInt = b.lcOff.toInt + (idx * 4 : Nat))
    (hconserve : 8 * (inPos : Int) - (bits : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int))
    (hrv_agree : Loop64RegsAgree b rv inPos outPos bits hold8)
    (hrv_here : rv.here = .ptr b.lcBid hereOff)
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (outPos' bits' hold8' : Nat),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → outPos < outPos' →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_body.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (bits' hold8' mode' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 mode')) →
      (mode' = 16191 ∨ mode' = 16209) →
      ((mode' = 16209 →
        ∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
          bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
          ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
        (mode' ≠ 16209 → m'.blocks b.sb = s0.mem.blocks b.sb)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' b.ob b.begPos outPos b.outCap → m'.blocks b.ob = m.blocks b.ob →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos - bits' / 8 ≤ b.inCap - 6 →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      k_body.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_len : ∀ (rv' : InffastRegs) (bits' hold8' idx' : Nat) (hereOff' : Int64),
      (if idx' < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.lcnt →
      hereOff'.toInt = b.lcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      rv'.here = .ptr b.lcBid hereOff' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_body.onGoto "dolen8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os })
    (hk_goto_dist : ∀ (rv' : InffastRegs) (bits' hold8' len' idx' : Nat) (hereOff' : Int64),
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos outPos bits' hold8' →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      inffastLoop64Meas ⟨rv'.toEnv, [], m, s0.os⟩ < 8 * (b.inCap - inPos) + bits →
      k_body.onGoto "dodist8" { regs := rv'.toEnv, stack := [], mem := m, os := s0.os }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
      k_body { regs := rv.toEnv, stack := [], mem := m, os := s0.os }
      (AnnStmt.labelStmt "dolen8" AnnStmt.nop :: AnnStmt.ofCStmtListWithStack [] inffastDolen8TailStmts) := by
  rw [vcStmtListGen_cons_nonempty (by dsimp [AnnStmt.ofCStmtListWithStack, inffastDolen8TailStmts]; exact List.cons_ne_nil _ _),
    vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk]
  dsimp only
  exact inffast_dolen8_vc h userExt b hm_next hmut_ob hcb hin_ge hin_le hout_ge hout_le
    hbits_ge hbits_lt hhold8_lt hidx_lt hhereOff hconserve hrv_agree hrv_here
    hk_norm hk_brk hk_goto_len hk_goto_dist

theorem inffast_loop64_body_core_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_outer k_loop : ContPost} {s0 : SymState}
    {meas0 : Nat} {s1 : SymState}
    (hinv : Loop64Inv prog s0 meas0 s1)
    (hk_done : ∀ s, Loop64Done prog s0 s → k_outer.normal s)
    (hk_brk : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' mode' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 mode')) →
      (mode' = 16191 ∨ mode' = 16209) →
      ((mode' = 16209 →
        ∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
          bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
          ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
        (mode' ≠ 16209 → m'.blocks b.sb = s0.mem.blocks b.sb)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos' - bits' / 8 ≤ b.inCap - 6 → inPos' ≤ b.inCap →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      k_outer.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_len : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' idx' : Nat) (hereOff' : Int64),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.inOff0.toInt.toNat ≤ inPos' → inPos' ≤ b.inCap - 5 →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap - 273 → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      (if idx' < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.lcnt →
      hereOff'.toInt = b.lcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.lcBid hereOff' →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0 →
      Dolen8Inv prog s0 (inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_dist : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' len' idx' : Nat) (hereOff' : Int64),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.inOff0.toInt.toNat ≤ inPos' → inPos' ≤ b.inCap - 5 →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap - 273 → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0 →
      Dodist8Inv prog s0 (inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_loop_norm : ∀ s2,
      vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv s2 [] []
        inffastLoop64Cond (fun vc _ s3 _ _ =>
          vcBranch vc (inffastLoop64Meas s3 < meas0 ∧ Loop64Inv prog s0 (inffastLoop64Meas s3) s3)
            (k_outer.normal s3)) →
      k_loop.normal s2)
    (hk_loop_brk : ∀ s2, k_outer.normal s2 → k_loop.onBreak s2)
    (hk_loop_cont : ∀ s2,
      vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv s2 [] []
        inffastLoop64Cond (fun vc _ s3 _ _ =>
          vcBranch vc (inffastLoop64Meas s3 < meas0 ∧ Loop64Inv prog s0 (inffastLoop64Meas s3) s3)
            (k_outer.normal s3)) →
      k_loop.onContinue s2)
    (hk_loop_goto_len : ∀ s3, inffastLoop64Meas s3 < meas0 →
      Dolen8Inv prog s0 (inffastLoop64Meas s3) s3 → k_loop.onGoto "dolen8" s3)
    (hk_loop_goto_dist : ∀ s3, inffastLoop64Meas s3 < meas0 →
      Dodist8Inv prog s0 (inffastLoop64Meas s3) s3 → k_loop.onGoto "dodist8" s3) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
      k_loop s1 inffastLoop64BodyAnn := by
  rcases hinv with ⟨b, rv, inPos, outPos, bits, hold8, hs1_regs, hs1_stk, hs1_os, hmeas0,
    hin_ge, hin_le, hout_ge, hout_le, hbits_lt, hhold8_lt, hconserve, hmut_ob, hcb, hrv_agree, hob1⟩
  rcases s1 with ⟨s1_regs, s1_stk, s1_mem, s1_os⟩
  dsimp only at hs1_regs hs1_stk hs1_os ⊢
  subst hs1_regs hs1_stk hs1_os
  have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
  have h275_le : 275 ≤ b.outCap := by have := b.hout_275; omega
  have hin_buf : ROByteBuf s1_mem b.ib b.inOff0.toInt.toNat b.inCap :=
    ROByteBuf.of_memMut_ne b.hin0_buf hmut_ob b.hib_ob
  have hin_fit1 : inPos + 8 ≤ b.inCap := by omega
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  have hrv_agree0 : Loop64RegsAgree b rv inPos outPos bits hold8 :=
    ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  have hm1_ob0_some : (s0.mem.blocks b.ob).isSome = true := by
    rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
  have mk_eff_ob : ∀ m' (hmut' : MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap),
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) := by
    intro m' hmut'
    exact LocalEffect.step_memMutRange
      (⟨Nat.le_refl _, rfl, fun _ _ _ _ _ => rfl,
        fun _ blk hb _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
        fun _ hf => False.elim hf, fun _ _ hn hs => False.elim (by rw [hn] at hs; cases hs)⟩ :
        LocalEffect s0.mem s0.mem s0.os s0.os
          (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
          (fun _ => False) (fun _ => False) (fun _ => False))
      hmut' hm1_ob0_some
      ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl⟩
      (fun i hi1 hi2 => ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
  dsimp only [inffastLoop64BodyAnn, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack]
  simp only [inffastLoop64BodyStmts, List.cons_append, List.nil_append,
    AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmtWithStack]
  rw [vcStmtGen_block_cons_mk]
  -- `[0..2]` refill 1
  change vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts
      prog.globalEnv retTy _ { regs := rv.toEnv, stack := [], mem := s1_mem, os := s0.os }
      (AnnStmt.ofCStmtList
        [ CStmt.expr (CExpr.assign .orEq (CExpr.var "hold8")
            (CExpr.binary .shl ((CExpr.var "load64").call [CExpr.var "in"]) (CExpr.var "bits"))),
          CStmt.expr (CExpr.assign .addEq (CExpr.var "in")
            (CExpr.binary .shr (CExpr.binary .sub (CExpr.lit 63) (CExpr.var "bits")).paren (CExpr.lit 3))),
          CStmt.expr (CExpr.assign .orEq (CExpr.var "bits") (CExpr.lit 56)) ] ++
        AnnStmt.ofCStmtList
          [ CStmt.expr (CExpr.assign .eq (CExpr.var "here")
              (CExpr.binary .add (CExpr.var "lcode")
                (CExpr.binary .bitAnd (CExpr.var "hold8") (CExpr.var "lmask")).paren)),
            (match inffastLoop64BodyStmts.drop 4 with | s :: _ => s | _ => .nop),
            CStmt.labelStmt "dolen8" CStmt.nop ] ++ AnnStmt.ofCStmtList inffastDolen8TailStmts)
  refine inffast_refill64_vc h userExt hin_buf hin_ge hin_fit1 hbits_lt hrv_in hrv_hold8 hrv_bits ?_
  intro hold8_1 m1; dsimp only; intro hm1_unch hhold8_1_lt
  let inPos1 := inPos + (63 - bits) / 8
  let bits1 := 56 + bits % 8
  have hin1_le9 : inPos1 ≤ b.inCap - 9 := by
    have : (63 - bits) / 8 ≤ 7 := by omega
    dsimp [inPos1]; omega
  have hbits1_ge : 56 ≤ bits1 := by dsimp [bits1]; omega
  have hbits1_lt : bits1 < 64 := by dsimp [bits1]; have := Nat.mod_lt bits (by decide : 0 < 8); omega
  have hcur1 : 8 * (inPos1 : Int) - (bits1 : Int) = 8 * (inPos : Int) - (bits : Int) := by
    dsimp [inPos1, bits1]
    have hmod := Nat.div_add_mod bits 8
    have h1 := refill64_bit_cursor_eq hbits_lt
    omega
  have hm1_next' : s0.mem.nextBlock ≤ m1.nextBlock := by
    rcases hmut_ob with ⟨hm01, _⟩; exact Nat.le_trans hm01 hm1_unch.1
  have hmut1 : MemMutRange s0.mem m1 b.ob b.outOff0.toInt.toNat b.outCap :=
    hmut_ob.trans ⟨hm1_unch.1, fun b' _ => hm1_unch.2 b',
      fun blk hb => ⟨blk, (hm1_unch.2 _).trans hb, BlockMetaEq.refl blk, fun _ _ => rfl⟩⟩
  have hcb1 : CursorBuf m1 b.ob b.begPos outPos b.outCap := hcb.blocks_eq (hm1_unch.2 _)
  let rv1 : InffastRegs :=
    { { { rv with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8_1) }
        with inPtr := .ptr b.ib (Int64.ofNat inPos1) }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits1) }
  have hrv1_agree : Loop64RegsAgree b rv1 inPos1 outPos bits1 hold8_1 :=
    ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmtListWithStack, List.map, List.append]
  -- `[3]` `here = lcode + (hold8 & lmask);`
  refine inffast_load_lhere_vc h userExt b hmut1 hrv1_agree ?_
  intro idx1 hereOff1 opv1 bitsv1 valv1 hidx1_root hidx1_lt hhere1_toInt
    hopv1_lt hbitsv1_lt hvalv1_lt hslot1 hst_here1
  let rv1_h : InffastRegs := { rv1 with here := .ptr b.lcBid hereOff1 }
  have hrv1_h_agree : Loop64RegsAgree b rv1_h inPos1 outPos bits1 hold8_1 :=
    ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, hrv_out, hrv_beg, hrv_end, hrv_wsize,
      hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
      hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
  -- Shared `dolen8` continuation helper for after the fast-literal `if`
  have run_dolen8 : ∀ {k_body : ContPost} {m_d : Mem} {rv_d : InffastRegs}
      {inPos_d outPos_d bits_d hold8_d idx_d : Nat} {hereOff_d : Int64},
      (∀ s1, k_loop.normal (s1.exitBlock (List.length rv.toEnv) 0) → k_body.normal s1) →
      (∀ s1, k_loop.onBreak (s1.exitBlock (List.length rv.toEnv) 0) → k_body.onBreak s1) →
      (∀ s1, k_loop.onContinue (s1.exitBlock (List.length rv.toEnv) 0) → k_body.onContinue s1) →
      (∀ s3, k_loop.onGoto "dolen8" (s3.exitBlock (List.length rv.toEnv) 0) → k_body.onGoto "dolen8" s3) →
      (∀ s3, k_loop.onGoto "dodist8" (s3.exitBlock (List.length rv.toEnv) 0) → k_body.onGoto "dodist8" s3) →
      s0.mem.nextBlock ≤ m_d.nextBlock →
      MemMutRange s0.mem m_d b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m_d b.ob b.begPos outPos_d b.outCap →
      (outPos_d = b.outOff0.toInt.toNat → m_d.blocks b.ob = s0.mem.blocks b.ob) →
      b.inOff0.toInt.toNat ≤ inPos_d → inPos_d ≤ b.inCap - 5 →
      b.outOff0.toInt.toNat ≤ outPos_d → outPos_d ≤ b.outCap - 273 →
      56 ≤ bits_d → bits_d < 64 → hold8_d < 2 ^ 64 →
      idx_d < b.lcnt →
      hereOff_d.toInt = b.lcOff.toInt + (idx_d * 4 : Nat) →
      8 * (inPos_d : Int) - (bits_d : Int) ≥ 8 * (inPos : Int) - (bits : Int) →
      Loop64RegsAgree b rv_d inPos_d outPos_d bits_d hold8_d →
      rv_d.here = .ptr b.lcBid hereOff_d →
      vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
        k_body
        { regs := rv_d.toEnv, stack := [], mem := m_d, os := s0.os }
        (AnnStmt.labelStmt "dolen8" AnnStmt.nop :: AnnStmt.ofCStmtListWithStack [] inffastDolen8TailStmts) := by
    intro k_body m_d rv_d inPos_d outPos_d bits_d hold8_d idx_d hereOff_d
      hk_b_norm hk_b_brk hk_b_cont hk_b_goto_len hk_b_goto_dist
      hm_d_next hmut_d hcb_d hob_d
      hin_d_ge hin_d_le hout_d_ge hout_d_le hbits_d_ge hbits_d_lt hhold8_d_lt hidx_d_lt
      hhere_d_toInt hcur_d_ge hrv_d_agree hrv_d_here
    have hmeas_d_le : 8 * (b.inCap - inPos_d) + bits_d ≤ meas0 := by omega
    refine inffast_dolen8_entry_vc h userExt b (rv := rv_d) (k_body := k_body)
      hm_d_next hmut_d hcb_d hin_d_ge hin_d_le
      hout_d_ge hout_d_le (by by_cases idx_d < 2 ^ b.lenbits <;> simp only [*, ↓reduceIte] <;> omega)
      hbits_d_lt hhold8_d_lt hidx_d_lt hhere_d_toInt (by omega) hrv_d_agree hrv_d_here ?_ ?_ ?_ ?_
    · intro m' rv' outPos' bits' hold8' hm_next' hmut_ob' hcb' hout_ge' hout_le' hlt'
        hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' hconserve' hrv'_agree hmeas''
      apply hk_b_norm
      rw [show List.length rv.toEnv = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      apply hk_loop_norm
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0 := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact inffast_loop64_afterBody_vc h userExt b hm_next' (mk_eff_ob m' hmut_ob')
        hmut_ob' hcb' hout_ge' hout_le' hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' (by omega)
        (by omega) hrv'_agree hmeas_lt' (fun h => absurd h (by omega)) hk_done
    · intro m' rv' bits' hold8' mode' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
        hstate' hstate_mode' hmode' hmsg' hstate_sane' hcb' hobq hbits'_ge8 hbits'_lt64 hhold8'_lt
        hin_cap' hconserve' hrv'_agree
      apply hk_b_brk
      rw [show List.length rv.toEnv = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      apply hk_loop_brk
      exact hk_brk b m' rv' inPos_d outPos_d bits' hold8' mode' strmVals' stateVals' hm_next'
        heff' hstrm' hstrm_state' hstate' hstate_mode' hmode' hmsg' hstate_sane' hcb'
        hout_d_ge (by omega) (fun h => hobq.trans (hob_d h)) hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' (by omega)
        hconserve' hrv'_agree
    · intro rv' bits' hold8' idx' hereOff' hbits'_root hbits'_lt64 hhold8'_lt hidx'_lt
        hhereOff'_toInt hconserve' hrv'_agree hrv'_here hmeas''
      apply hk_b_goto_len
      rw [show List.length rv.toEnv = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], m_d, s0.os⟩ < meas0 := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact hk_loop_goto_len _ hmeas_lt'
        (hk_goto_len b m_d rv' inPos_d outPos_d bits' hold8' idx' hereOff'
          hm_d_next hmut_d hcb_d hin_d_ge hin_d_le hout_d_ge hout_d_le hob_d hbits'_root hbits'_lt64
          hhold8'_lt hidx'_lt hhereOff'_toInt hrv'_here (by omega) hrv'_agree hmeas_lt')
    · intro rv' bits' hold8' len' idx' hereOff' hlen'_ge hlen'_le hbits'_root hbits'_lt64
        hhold8'_lt hidx'_lt hhereOff'_toInt hconserve' hrv'_agree hrv'_here hrv'_len hmeas''
      apply hk_b_goto_dist
      rw [show List.length rv.toEnv = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], m_d, s0.os⟩ < meas0 := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact hk_loop_goto_dist _ hmeas_lt'
        (hk_goto_dist b m_d rv' inPos_d outPos_d bits' hold8' len' idx' hereOff'
          hm_d_next hmut_d hcb_d hin_d_ge hin_d_le hout_d_ge hout_d_le hob_d hlen'_ge hlen'_le hbits'_root
          hbits'_lt64 hhold8'_lt hidx'_lt hhereOff'_toInt hrv'_here hrv'_len hconserve' hrv'_agree hmeas_lt')
  -- `[4]` `if (here->op == 0) { ... }`
  rw [vcStmtListGen_cons_nonempty (by intro heq; cases heq)]
  dsimp only [inffastLoop64BodyStmts, List.cons_append, List.drop, AnnStmt.ofCStmtWithStack]
  rw [vcStmtGen_ifStmt_none_mk]; vc_unfold_to_loop
  refine vcExprR_here_op (rv := rv1_h) b.htags rfl hst_here1 ?_
  vc_unfold
  by_cases hop1 : opv1 = 0
  · subst hop1
    constructor
    · intro _
      dsimp only [AnnStmt.ofCStmtListWithStack, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack, List.map]
      rw [vcStmtGen_block_cons_mk]
      have hprops1 := codeSlotEntry_len_props hslot1
      have hbitsv1_ge : 1 ≤ bitsv1 := hprops1.1
      have hbitsv1_le : bitsv1 ≤ 15 := hprops1.2.1
      have hout_fit1 : outPos + 1 ≤ b.outCap := by omega
      refine inffast_fastlit_step_vc h userExt b.htags hcb1 (by omega) hout_fit1
        hbitsv1_ge hbitsv1_le (by omega) hbits1_lt hvalv1_lt hrv_out rfl rfl rfl hst_here1 ?_
      intro m2 hold8_2 hhold8_2_lt hcb2 hmut2
      let bits2 := bits1 - bitsv1
      have hbits2_ge41 : 41 ≤ bits2 := by dsimp [bits2]; omega
      have hbits2_lt : bits2 < 64 := by dsimp [bits2]; omega
      have hm2_next : s0.mem.nextBlock ≤ m2.nextBlock := Nat.le_trans hm1_next' hmut2.1
      have hmut2_wide : MemMutRange m1 m2 b.ob b.outOff0.toInt.toNat b.outCap :=
        ⟨hmut2.1, hmut2.2.1, fun blk hb =>
          let ⟨blk', hb', hm, hby⟩ := hmut2.2.2 blk hb
          ⟨blk', hb', hm, fun i hi => hby i (hi.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩⟩
      have hmut_ob2 : MemMutRange s0.mem m2 b.ob b.outOff0.toInt.toNat b.outCap :=
        hmut1.trans hmut2_wide
      let rv2 : InffastRegs :=
        { { { rv1_h with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8_2) }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits2) }
            with outPtr := .ptr b.ob (Int64.ofNat (outPos + 1)) }
      have hrv2_agree : Loop64RegsAgree b rv2 inPos1 (outPos + 1) bits2 hold8_2 :=
        ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
          hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
          hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
      -- Shared `refill 2` + exit block 1 + `dolen8` helper for `op2 ≠ 0` or `op3 ≠ 0`
      have run_after_fastlits : ∀ {k_post : ContPost} {m_f : Mem} {rv_f : InffastRegs}
          {outPos_f bits_f hold8_f idx_f : Nat} {hereOff_f : Int64},
          (∀ s1, vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts
            prog.globalEnv retTy
            { normal := fun s1 => k_loop.normal (s1.exitBlock (List.length rv.toEnv) 0),
              onBreak := fun s1 => k_loop.onBreak (s1.exitBlock (List.length rv.toEnv) 0),
              onContinue := fun s1 => k_loop.onContinue (s1.exitBlock (List.length rv.toEnv) 0),
              onReturn := k_loop.onReturn,
              onGoto := fun lbl s3 =>
                k_loop.onGoto lbl (s3.exitBlock (List.length rv.toEnv) 0) }
            (s1.exitBlock (List.length rv1_h.toEnv) 0)
            (AnnStmt.labelStmt "dolen8" AnnStmt.nop :: AnnStmt.ofCStmtListWithStack [] inffastDolen8TailStmts) →
            k_post.normal s1) →
          s0.mem.nextBlock ≤ m_f.nextBlock →
          MemMutRange s0.mem m_f b.ob b.outOff0.toInt.toNat b.outCap →
          CursorBuf m_f b.ob b.begPos outPos_f b.outCap →
          b.outOff0.toInt.toNat ≤ outPos_f → outPos_f ≤ b.outCap - 273 →
          b.outOff0.toInt.toNat < outPos_f →
          26 ≤ bits_f → bits_f < 64 → hold8_f < 2 ^ 64 →
          idx_f < b.lcnt →
          hereOff_f.toInt = b.lcOff.toInt + (idx_f * 4 : Nat) →
          8 * (inPos1 : Int) - (bits_f : Int) ≥ 8 * (inPos : Int) - (bits : Int) + 1 →
          Loop64RegsAgree b rv_f inPos1 outPos_f bits_f hold8_f →
          rv_f.here = .ptr b.lcBid hereOff_f →
          vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts
            prog.globalEnv retTy k_post
            { regs := rv_f.toEnv, stack := [], mem := m_f, os := s0.os }
            (AnnStmt.ofCStmtList
              [ CStmt.expr (CExpr.assign .orEq (CExpr.var "hold8")
                  (CExpr.binary .shl ((CExpr.var "load64").call [CExpr.var "in"]) (CExpr.var "bits"))),
                CStmt.expr (CExpr.assign .addEq (CExpr.var "in")
                  (CExpr.binary .shr (CExpr.binary .sub (CExpr.lit 63) (CExpr.var "bits")).paren (CExpr.lit 3))),
                CStmt.expr (CExpr.assign .orEq (CExpr.var "bits") (CExpr.lit 56)) ] ++ []) := by
        intro k_post m_f rv_f outPos_f bits_f hold8_f idx_f hereOff_f hk_post hm_f_next hmut_f hcb_f
          hout_f_ge hout_f_le hout_f_gt hbits_f_ge hbits_f_lt hhold8_f_lt hidx_f_lt hhere_f_toInt
          hcur_f_ge hrv_f_agree hrv_f_here
        refine inffast_loop64_after_fastlits_vc h userExt b (k_if := k_post)
          hm_f_next hmut_f hcb_f
          (by omega) hin1_le9 hout_f_ge hout_f_le hbits_f_ge hbits_f_lt hhold8_f_lt
          hidx_f_lt hhere_f_toInt (by omega) hrv_f_agree hrv_f_here ?_
        intro m_r rv_r inPos_r bits_r hold8_r _ hm_r_next hmut_r hcb_r hin_r_ge hin_r_le
          hbits_r_ge hbits_r_lt hhold8_r_lt hcur_r_eq hrv_r_agree hrv_r_here
        apply hk_post
        rw [show List.length rv1_h.toEnv = 27 from rfl, exitBlock_inffastRegs rv_r 27 0 rfl rfl]
        exact run_dolen8 (fun _ hs => hs) (fun _ hs => hs) (fun _ hs => hs)
          (fun _ hs => hs) (fun _ hs => hs)
          hm_r_next hmut_r hcb_r (fun h => absurd h (by omega)) hin_r_ge hin_r_le hout_f_ge hout_f_le
          hbits_r_ge hbits_r_lt hhold8_r_lt hidx_f_lt hhere_f_toInt (by omega) hrv_r_agree hrv_r_here
      -- Load 2nd `here`
      refine inffast_load_lhere_vc h userExt b hmut_ob2 hrv2_agree ?_
      intro idx2 hereOff2 opv2 bitsv2 valv2 hidx2_root hidx2_lt hhere2_toInt
        hopv2_lt hbitsv2_lt hvalv2_lt hslot2 hst_here2
      let rv2_h : InffastRegs := { rv2 with here := .ptr b.lcBid hereOff2 }
      have hrv2_h_agree : Loop64RegsAgree b rv2_h inPos1 (outPos + 1) bits2 hold8_2 :=
        ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
          hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
          hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
      rw [vcStmtListGen_cons_nonempty (by intro heq; cases heq)]
      rw [vcStmtGen_ifStmt_none_mk]; vc_unfold_to_loop
      refine vcExprR_here_op (rv := rv2_h) b.htags rfl hst_here2 ?_
      vc_unfold
      by_cases hop2 : opv2 = 0
      · subst hop2
        constructor
        · intro _
          rw [vcStmtGen_block_cons_mk]
          have hprops2 := codeSlotEntry_len_props hslot2
          have hbitsv2_ge : 1 ≤ bitsv2 := hprops2.1
          have hbitsv2_le : bitsv2 ≤ 15 := hprops2.2.1
          have hout_fit2 : outPos + 1 + 1 ≤ b.outCap := by omega
          refine inffast_fastlit_step_vc h userExt b.htags hcb2 (by omega) hout_fit2
            hbitsv2_ge hbitsv2_le (by omega) hbits2_lt hvalv2_lt rfl rfl rfl rfl hst_here2 ?_
          intro m3 hold8_3 hhold8_3_lt hcb3 hmut3
          let bits3 := bits2 - bitsv2
          have hbits3_ge26 : 26 ≤ bits3 := by dsimp [bits3]; omega
          have hbits3_lt : bits3 < 64 := by dsimp [bits3]; omega
          have hm3_next : s0.mem.nextBlock ≤ m3.nextBlock := Nat.le_trans hm2_next hmut3.1
          have hmut3_wide : MemMutRange m2 m3 b.ob b.outOff0.toInt.toNat b.outCap :=
            ⟨hmut3.1, hmut3.2.1, fun blk hb =>
              let ⟨blk', hb', hm, hby⟩ := hmut3.2.2 blk hb
              ⟨blk', hb', hm, fun i hi => hby i (hi.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩⟩
          have hmut_ob3 : MemMutRange s0.mem m3 b.ob b.outOff0.toInt.toNat b.outCap :=
            hmut_ob2.trans hmut3_wide
          let rv3 : InffastRegs :=
            { { { rv2_h with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8_3) }
                with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits3) }
                with outPtr := .ptr b.ob (Int64.ofNat (outPos + 1 + 1)) }
          have hrv3_agree : Loop64RegsAgree b rv3 inPos1 (outPos + 1 + 1) bits3 hold8_3 :=
            ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
              hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
              hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
          -- Load 3rd `here`
          refine inffast_load_lhere_vc h userExt b hmut_ob3 hrv3_agree ?_
          intro idx3 hereOff3 opv3 bitsv3 valv3 _ hidx3_lt hhere3_toInt
            hopv3_lt hbitsv3_lt hvalv3_lt hslot3 hst_here3
          let rv3_h : InffastRegs := { rv3 with here := .ptr b.lcBid hereOff3 }
          have hrv3_h_agree : Loop64RegsAgree b rv3_h inPos1 (outPos + 1 + 1) bits3 hold8_3 :=
            ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
              hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
              hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
          rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]; vc_unfold_to_loop
          refine vcExprR_here_op (rv := rv3_h) b.htags rfl hst_here3 ?_
          vc_unfold
          by_cases hop3 : opv3 = 0
          · subst hop3
            constructor
            · intro _
              rw [vcStmtGen_block_cons_mk]
              have hprops3 := codeSlotEntry_len_props hslot3
              have hbitsv3_ge : 1 ≤ bitsv3 := hprops3.1
              have hbitsv3_le : bitsv3 ≤ 15 := hprops3.2.1
              have hout_fit3 : outPos + 1 + 1 + 1 ≤ b.outCap := by omega
              refine inffast_fastlit_step_vc h userExt b.htags hcb3 (by omega) hout_fit3
                hbitsv3_ge hbitsv3_le (by omega) hbits3_lt hvalv3_lt rfl rfl rfl rfl hst_here3 ?_
              intro m4 hold8_4 hhold8_4_lt hcb4 hmut4
              let bits4 := bits3 - bitsv3
              have hbits4_ge11 : 11 ≤ bits4 := by dsimp [bits4]; omega
              have hbits4_lt : bits4 < 64 := by dsimp [bits4]; omega
              have hm4_next : s0.mem.nextBlock ≤ m4.nextBlock := Nat.le_trans hm3_next hmut4.1
              have hmut4_wide : MemMutRange m3 m4 b.ob b.outOff0.toInt.toNat b.outCap :=
                ⟨hmut4.1, hmut4.2.1, fun blk hb =>
                  let ⟨blk', hb', hm, hby⟩ := hmut4.2.2 blk hb
                  ⟨blk', hb', hm, fun i hi => hby i (hi.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))⟩⟩
              have hmut_ob4 : MemMutRange s0.mem m4 b.ob b.outOff0.toInt.toNat b.outCap :=
                hmut_ob3.trans hmut4_wide
              let rv4 : InffastRegs :=
                { { { rv3_h with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8_4) }
                    with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits4) }
                    with outPtr := .ptr b.ob (Int64.ofNat (outPos + 1 + 1 + 1)) }
              have hrv4_agree : Loop64RegsAgree b rv4 inPos1 (outPos + 1 + 1 + 1) bits4 hold8_4 :=
                ⟨hrv_strm, hrv_start, hrv_state, rfl, hrv_last, rfl, hrv_beg, hrv_end, hrv_wsize,
                  hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, rfl, hrv_lcode, hrv_dcode,
                  hrv_lmask, hrv_dmask, rfl, hrv_last8, hrv_end8⟩
              rw [vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
              dsimp only
              rw [List.length_nil, show List.length rv3_h.toEnv = 27 from rfl]
              rw [exitBlock_inffastRegs rv4 27 0 rfl rfl]
              rw [show List.length rv2_h.toEnv = 27 from rfl, exitBlock_inffastRegs rv4 27 0 rfl rfl]
              rw [show List.length rv1_h.toEnv = 27 from rfl, exitBlock_inffastRegs rv4 27 0 rfl rfl]
              rw [show List.length rv.toEnv = 27 from rfl, exitBlock_inffastRegs rv4 27 0 rfl rfl]
              have hmeas_lt4 : inffastLoop64Meas ⟨rv4.toEnv, [], m4, s0.os⟩ < meas0 := by
                rw [inffastLoop64Meas_eq b hrv4_agree (by omega) hbits4_lt]; omega
              apply hk_loop_cont
              exact inffast_loop64_afterBody_vc h userExt b hm4_next (mk_eff_ob m4 hmut_ob4)
                hmut_ob4 hcb4 (by omega) (by omega) (by omega) hbits4_lt hhold8_4_lt
                (by omega) (by omega) (by omega) hrv4_agree hmeas_lt4 (fun h => absurd h (by omega)) hk_done
            · intro h0; exfalso; exact h0 (by decide)
          · have hcond3_f : (((BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.u8.bits opv3).toNat).toInt ==
                (BitVec.ofInt IntKind.i32.bits 0).toInt)) = false := by
              have h8 : (BitVec.ofNat IntKind.u8.bits opv3).toNat = opv3 := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hopv3_lt
              have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
              rw [h8, h0, BitVec.toInt_ofInt, show IntKind.i32.bits = 32 from rfl,
                Int.bmod_eq_of_le (by omega) (by omega), beq_eq_false_iff_ne]; omega
            constructor
            · intro h0; exfalso; rw [hcond3_f] at h0; exact absurd h0 (by decide)
            · intro _
              rw [show List.length rv2_h.toEnv = 27 from rfl, exitBlock_inffastRegs rv3_h 27 0 rfl rfl]
              exact run_after_fastlits (fun _ hs => hs) hm3_next hmut_ob3 hcb3 (by omega) (by omega) (by omega)
                hbits3_ge26 hbits3_lt hhold8_3_lt hidx3_lt hhere3_toInt (by omega) hrv3_h_agree rfl
        · intro h0; exfalso; exact h0 (by decide)
      · have hcond2_f : (((BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.u8.bits opv2).toNat).toInt ==
            (BitVec.ofInt IntKind.i32.bits 0).toInt)) = false := by
          have h8 : (BitVec.ofNat IntKind.u8.bits opv2).toNat = opv2 := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hopv2_lt
          have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
          rw [h8, h0, BitVec.toInt_ofInt, show IntKind.i32.bits = 32 from rfl,
            Int.bmod_eq_of_le (by omega) (by omega), beq_eq_false_iff_ne]; omega
        constructor
        · intro h0; exfalso; rw [hcond2_f] at h0; exact absurd h0 (by decide)
        · intro _
          exact run_after_fastlits (fun _ hs => hs) hm2_next hmut_ob2 hcb2 (by omega) (by omega) (by omega)
            (by omega) hbits2_lt hhold8_2_lt hidx2_lt hhere2_toInt (by omega) hrv2_h_agree rfl
    · intro h0; exfalso; exact h0 (by decide)
  · have hcond1_f : (((BitVec.ofInt IntKind.i32.bits (BitVec.ofNat IntKind.u8.bits opv1).toNat).toInt ==
        (BitVec.ofInt IntKind.i32.bits 0).toInt)) = false := by
      have h8 : (BitVec.ofNat IntKind.u8.bits opv1).toNat = opv1 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hopv1_lt
      have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
      rw [h8, h0, BitVec.toInt_ofInt, show IntKind.i32.bits = 32 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega), beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hcond1_f] at h0; exact absurd h0 (by decide)
    · intro _
      have hin1_ge : b.inOff0.toInt.toNat ≤ inPos1 := Nat.le_trans hin_ge (Nat.le_add_right _ _)
      have hin1_le5 : inPos1 ≤ b.inCap - 5 :=
        Nat.le_trans hin1_le9 (Nat.sub_le_sub_left (by decide) b.inCap)
      have hout_le273 : outPos ≤ b.outCap - 273 :=
        Nat.le_trans hout_le (Nat.sub_le_sub_left (by decide) b.outCap)
      have hcur1_ge : 8 * (inPos1 : Int) - (bits1 : Int) ≥ 8 * (inPos : Int) - (bits : Int) :=
        Int.le_of_eq hcur1.symm
      exact run_dolen8 (fun _ hs => hs) (fun _ hs => hs) (fun _ hs => hs)
        (fun _ hs => hs) (fun _ hs => hs)
        hm1_next' hmut1 hcb1 (fun h => (hm1_unch.2 b.ob).trans (hob1 h)) hin1_ge hin1_le5 hout_ge hout_le273
        hbits1_ge hbits1_lt hhold8_1_lt hidx1_lt hhere1_toInt hcur1_ge hrv1_h_agree rfl

theorem inffast_loop64_body_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_outer : ContPost} {s0 : SymState}
    {meas0 : Nat} {s1 : SymState}
    (hinv : Loop64Inv prog s0 meas0 s1)
    (hk_done : ∀ s, Loop64Done prog s0 s → k_outer.normal s)
    (hk_brk : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' mode' : Nat) (strmVals' stateVals' : FieldVals),
      s0.mem.nextBlock ≤ m'.nextBlock →
      LocalEffect s0.mem m' s0.os s0.os
        (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' b.sb b.soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr b.stBid 0) →
      StructAt prog.tags m' b.stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 mode')) →
      (mode' = 16191 ∨ mode' = 16209) →
      ((mode' = 16209 →
        ∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
          bmsg ≠ b.ob ∧ bmsg ≠ b.sb ∧ bmsg ≠ b.stBid ∧ CString m' msg ∧
          ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ s0.mem.nextBlock ≤ bmsg) ∧
        (mode' ≠ 16209 → m'.blocks b.sb = s0.mem.blocks b.sb)) →
      stateVals' "sane" = some (.int .i32 1) →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      8 ≤ bits' → bits' < 64 → hold8' < 2 ^ 64 →
      inPos' - bits' / 8 ≤ b.inCap - 6 → inPos' ≤ b.inCap →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      k_outer.normal { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_len : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' idx' : Nat) (hereOff' : Int64),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.inOff0.toInt.toNat ≤ inPos' → inPos' ≤ b.inCap - 5 →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap - 273 → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      (if idx' < 2 ^ b.lenbits then 56 else 56 - b.lenbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.lcnt →
      hereOff'.toInt = b.lcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.lcBid hereOff' →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0 →
      Dolen8Inv prog s0 (inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := s0.os })
    (hk_goto_dist : ∀ (b : Loop64Base prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold8' len' idx' : Nat) (hereOff' : Int64),
      s0.mem.nextBlock ≤ m'.nextBlock →
      MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap →
      CursorBuf m' b.ob b.begPos outPos' b.outCap →
      b.inOff0.toInt.toNat ≤ inPos' → inPos' ≤ b.inCap - 5 →
      b.outOff0.toInt.toNat ≤ outPos' → outPos' ≤ b.outCap - 273 → (outPos' = b.outOff0.toInt.toNat → m'.blocks b.ob = s0.mem.blocks b.ob) →
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.distbits then 36 else 36 - b.distbits) ≤ bits' →
      bits' < 64 → hold8' < 2 ^ 64 →
      idx' < b.dcnt →
      hereOff'.toInt = b.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      8 * (inPos' : Int) - (bits' : Int) ≥ 8 * (b.inOff0.toInt : Int) - (b.bits0 : Int) + 1 →
      Loop64RegsAgree b rv' inPos' outPos' bits' hold8' →
      inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < meas0 →
      Dodist8Inv prog s0 (inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := s0.os }) :
    let afterBody := fun s2 =>
      vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv s2 [] []
        inffastLoop64Cond fun vc _ s3 _ _ =>
        vcBranch vc (inffastLoop64Meas s3 < meas0 ∧ Loop64Inv prog s0 (inffastLoop64Meas s3) s3)
          (k_outer.normal s3)
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
      { normal := afterBody, onBreak := k_outer.normal, onContinue := afterBody,
        onReturn := k_outer.onReturn,
        onGoto := fun lbl s3 =>
          match ([("dolen8", Dolen8Inv prog), ("dodist8", Dodist8Inv prog)]).lookup lbl with
          | some GSpec => inffastLoop64Meas s3 < meas0 ∧ GSpec s0 (inffastLoop64Meas s3) s3
          | none => AnnStmt.annHasLabel lbl inffastLoop64BodyAnn = false ∧ k_outer.onGoto lbl s3 }
      s1 inffastLoop64BodyAnn :=
  inffast_loop64_body_core_vc h userExt hinv hk_done hk_brk hk_goto_len hk_goto_dist
    (fun _ hs => hs) (fun _ hs => hs) (fun _ hs => hs)
    (fun _ h1 h2 => ⟨h1, h2⟩) (fun _ h1 h2 => ⟨h1, h2⟩)

theorem inffast_loop64_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost} {s0 : SymState}
    (hinit : Loop64Inv prog s0 (inffastLoop64Meas s0) s0)
    (hk_done : ∀ s, Loop64Done prog s0 s → k.normal s) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy k
      s0 (inffastLoop64Ann prog) := by
  dsimp only [inffastLoop64Ann]
  refine vcStmtGen_doWhileGotos_two_intro findGotoAnn_dolen8_loop64 findGotoAnn_dodist8_loop64
    hinit ?_ ?_ ?_
  · intro n s1 hinv
    refine inffast_loop64_body_vc h userExt hinv hk_done
      (fun b m' rv' inPos' outPos' bits' hold8' mode' strmVals' stateVals' hm' heff' hstrm'
        hstrm_st' hstate' hmode_rd hmode_ok hmsg_ok hstate_sane' hcb' hout_ge' hout_le' hob'
        hbits_ge' hbits_lt' hhold8_lt' hin_cap' hin_le' hcons' hrv_agree' =>
        hk_done _ ⟨b, rv', inPos', outPos', bits', hold8', mode', strmVals', stateVals',
          rfl, rfl, rfl,
          (by have := b.hinOff0_nonneg; have := b.hbits0; have := Nat.div_add_mod bits' 8; omega),
          hin_cap', hin_le', hout_ge', hout_le',
          hbits_lt', hhold8_lt', hcons', Or.inr hmode_ok,
          hmsg_ok,
          heff', hstrm', hstrm_st', hstate', hmode_rd, hstate_sane', hcb', hrv_agree',
          (fun hm => by rcases hmode_ok with rfl | rfl <;> cases hm), hob'⟩)
      (fun b m' rv' inPos' outPos' bits' hold8' idx' hereOff' hm' hmut' hcb' hin_ge' hin_le'
        hout_ge' hout_le' hob' hbits_root' hbits_lt' hhold8_lt' hidx_lt' hhereOff' hrv_here' hcons'
        hrv_agree' _ =>
        ⟨b, rv', inPos', outPos', bits', hold8', idx', hereOff', rfl, rfl, rfl,
          (inffastLoop64Meas_eq b hrv_agree' (by have := b.hin_16; omega) hbits_lt'),
          hin_ge', hin_le', hout_ge', hout_le', hbits_root', hbits_lt', hhold8_lt', hidx_lt',
          hhereOff', hrv_here', hcons', hmut', hcb', hrv_agree', hob'⟩)
      (fun b m' rv' inPos' outPos' bits' hold8' len' idx' hereOff' hm' hmut' hcb' hin_ge' hin_le'
        hout_ge' hout_le' hob' hlen_ge' hlen_le' hbits_root' hbits_lt' hhold8_lt' hidx_lt' hhereOff'
        hrv_here' hrv_len' hcons' hrv_agree' _ =>
        ⟨b, rv', inPos', outPos', bits', hold8', len', idx', hereOff', rfl, rfl, rfl,
          (inffastLoop64Meas_eq b hrv_agree' (by have := b.hin_16; omega) hbits_lt'),
          hin_ge', hin_le', hout_ge', hout_le', hlen_ge', hlen_le', hbits_root', hbits_lt',
          hhold8_lt', hidx_lt', hhereOff', hrv_here', hrv_len', hcons', hmut', hcb', hrv_agree', hob'⟩)
  · intro n sG hg1
    rcases hg1 with ⟨b, rv, inPos, outPos, bits, hold8, idx, hereOff, hsG_regs, hsG_stk, hsG_os,
      hn, hin_ge, hin_le, hout_ge, hout_le, hbits_ge, hbits_lt, hhold8_lt, hidx_lt, hhereOff,
      hrv_here, hconserve, hmut_ob, hcb, hrv_agree, hob1⟩
    rcases sG with ⟨sG_regs, sG_stk, sG_mem, sG_os⟩
    dsimp only at hsG_regs hsG_stk hsG_os ⊢
    subst hsG_regs hsG_stk hsG_os
    have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
    have h275_le : 275 ≤ b.outCap := by have := b.hout_275; omega
    have hm_next : s0.mem.nextBlock ≤ sG_mem.nextBlock := hmut_ob.1
    have hm_ob0_some : (s0.mem.blocks b.ob).isSome = true := by
      rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
    have mk_eff_ob : ∀ m' (hmut' : MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap),
        LocalEffect s0.mem m' s0.os s0.os
          (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
          (fun _ => False) (fun _ => False) (fun _ => False) := by
      intro m' hmut'
      exact LocalEffect.step_memMutRange
        (⟨Nat.le_refl _, rfl, fun _ _ _ _ _ => rfl,
          fun _ blk hb _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
          fun _ hf => False.elim hf, fun _ _ hn hs => False.elim (by rw [hn] at hs; cases hs)⟩ :
          LocalEffect s0.mem s0.mem s0.os s0.os
            (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
            (fun _ => False) (fun _ => False) (fun _ => False))
        hmut' hm_ob0_some
        ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl⟩
        (fun i hi1 hi2 => ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
    rw [vcStmtGen_nop_mk]
    simp only [vcFramesCont]
    rw [show List.length _ = 27 from rfl]
    refine inffast_dolen8_vc h userExt b hm_next hmut_ob hcb hin_ge hin_le hout_ge hout_le
      hbits_ge hbits_lt hhold8_lt hidx_lt hhereOff hconserve hrv_agree hrv_here ?_ ?_ ?_ ?_
    · intro m' rv' outPos' bits' hold8' hm_next' hmut_ob' hcb' hout_ge' hout_le' hlt'
        hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' hconserve' hrv'_agree hmeas''
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < n := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact inffast_loop64_afterBody_vc h userExt b hm_next' (mk_eff_ob m' hmut_ob')
        hmut_ob' hcb' hout_ge' hout_le' hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' (by omega)
        (by omega) hrv'_agree hmeas_lt' (fun h => absurd h (by omega)) hk_done
    · intro m' rv' bits' hold8' mode' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
        hstate' hstate_mode' hmode' hmsg' hstate_sane' hcb' hobq hbits'_ge8 hbits'_lt64 hhold8'_lt
        hin_cap' hconserve' hrv'_agree
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_done _ ⟨b, rv', inPos, outPos, bits', hold8', mode', strmVals', stateVals',
        rfl, rfl, rfl,
        (by have := b.hinOff0_nonneg; have := b.hbits0; have := Nat.div_add_mod bits' 8; omega),
        hin_cap', by omega, hout_ge, by omega,
        hbits'_lt64, hhold8'_lt, (by omega), Or.inr hmode',
        hmsg',
        heff', hstrm', hstrm_state', hstate', hstate_mode', hstate_sane', hcb', hrv'_agree,
        (fun hm => by rcases hmode' with rfl | rfl <;> cases hm), fun h => hobq.trans (hob1 h)⟩
    · intro rv' bits' hold8' idx' hereOff' hbits'_root hbits'_lt64 hhold8'_lt hidx'_lt
        hhereOff'_toInt hconserve' hrv'_agree hrv'_here hmeas''
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], sG_mem, s0.os⟩ < n := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos, outPos, bits', hold8', idx', hereOff', rfl, rfl, rfl,
        (inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64),
        hin_ge, hin_le, hout_ge, hout_le, hbits'_root, hbits'_lt64, hhold8'_lt, hidx'_lt,
        hhereOff'_toInt, hrv'_here, (by omega), hmut_ob, hcb, hrv'_agree, hob1⟩⟩
    · intro rv' bits' hold8' len' idx' hereOff' hlen'_ge hlen'_le hbits'_root hbits'_lt64
        hhold8'_lt hidx'_lt hhereOff'_toInt hconserve' hrv'_agree hrv'_here hrv'_len hmeas''
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], sG_mem, s0.os⟩ < n := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos, outPos, bits', hold8', len', idx', hereOff', rfl, rfl, rfl,
        (inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64),
        hin_ge, hin_le, hout_ge, hout_le, hlen'_ge, hlen'_le, hbits'_root, hbits'_lt64,
        hhold8'_lt, hidx'_lt, hhereOff'_toInt, hrv'_here, hrv'_len, hconserve', hmut_ob, hcb, hrv'_agree, hob1⟩⟩
  · intro n sG hg2
    rcases hg2 with ⟨b, rv, inPos, outPos, bits, hold8, len, idx, hereOff, hsG_regs, hsG_stk, hsG_os,
      hn, hin_ge, hin_le, hout_ge, hout_le, hlen_ge, hlen_le, hbits_ge, hbits_lt, hhold8_lt, hidx_lt,
      hhereOff, hrv_here, hrv_len, hconserve, hmut_ob, hcb, hrv_agree, hob1⟩
    rcases sG with ⟨sG_regs, sG_stk, sG_mem, sG_os⟩
    dsimp only at hsG_regs hsG_stk hsG_os ⊢
    subst hsG_regs hsG_stk hsG_os
    have h16_le : 16 ≤ b.inCap := by have := b.hin_16; omega
    have h275_le : 275 ≤ b.outCap := by have := b.hout_275; omega
    have hm_next : s0.mem.nextBlock ≤ sG_mem.nextBlock := hmut_ob.1
    have hm_ob0_some : (s0.mem.blocks b.ob).isSome = true := by
      rcases b.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
    have mk_eff_ob : ∀ m' (hmut' : MemMutRange s0.mem m' b.ob b.outOff0.toInt.toNat b.outCap),
        LocalEffect s0.mem m' s0.os s0.os
          (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
          (fun _ => False) (fun _ => False) (fun _ => False) := by
      intro m' hmut'
      exact LocalEffect.step_memMutRange
        (⟨Nat.le_refl _, rfl, fun _ _ _ _ _ => rfl,
          fun _ blk hb _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
          fun _ hf => False.elim hf, fun _ _ hn hs => False.elim (by rw [hn] at hs; cases hs)⟩ :
          LocalEffect s0.mem s0.mem s0.os s0.os
            (inffastMutRanges b.sb b.soff b.ob b.outOff0 b.outCap b.stBid)
            (fun _ => False) (fun _ => False) (fun _ => False))
        hmut' hm_ob0_some
        ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl⟩
        (fun i hi1 hi2 => ⟨(b.ob, b.outOff0.toInt.toNat, b.outCap), by simp [inffastMutRanges], rfl, hi1, hi2⟩)
    rw [vcStmtGen_nop_mk]
    simp only [vcFramesCont]
    rw [show List.length _ = 27 from rfl]
    refine inffast_dodist8_vc h userExt b hm_next hmut_ob hcb hin_ge hin_le hout_ge hout_le
      hlen_ge hlen_le hbits_ge hbits_lt hhold8_lt hidx_lt hhereOff hconserve hrv_agree
      hrv_here hrv_len ?_ ?_ ?_
    · intro m' rv' outPos' bits' hold8' hm_next' hmut_ob' hcb' hout_ge' hout_le' hlt'
        hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' hconserve' hrv'_agree hmeas''
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], m', s0.os⟩ < n := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact inffast_loop64_afterBody_vc h userExt b hm_next' (mk_eff_ob m' hmut_ob')
        hmut_ob' hcb' hout_ge' hout_le' hbits'_ge8 hbits'_lt64 hhold8'_lt hin_cap' (by omega)
        (by omega) hrv'_agree hmeas_lt' (fun h => absurd h (by omega)) hk_done
    · intro m' rv' bits' hold8' strmVals' stateVals' hm_next' heff' hstrm' hstrm_state'
        hstate' hstate_mode' hstate_sane' hmsg' hcb' hobq hbits'_ge8 hbits'_lt64 hhold8'_lt
        hin_cap' hconserve' hrv'_agree
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_done _ ⟨b, rv', inPos, outPos, bits', hold8', 16209, strmVals', stateVals',
        rfl, rfl, rfl,
        (by have := b.hinOff0_nonneg; have := b.hbits0; have := Nat.div_add_mod bits' 8; omega),
        hin_cap', by omega, hout_ge, by omega,
        hbits'_lt64, hhold8'_lt, (by omega), Or.inr (Or.inr rfl), ⟨fun _ => hmsg', fun hne => False.elim (hne rfl)⟩,
        heff', hstrm', hstrm_state', hstate', hstate_mode', hstate_sane', hcb', hrv'_agree,
        (fun hm => by cases hm), fun h => hobq.trans (hob1 h)⟩
    · intro rv' bits' hold8' idx' hereOff' hbits'_root hbits'_lt64 hhold8'_lt hidx'_lt
        hhereOff'_toInt hconserve' hrv'_agree hrv'_here _ hmeas''
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hmeas_lt' : inffastLoop64Meas ⟨rv'.toEnv, [], sG_mem, s0.os⟩ < n := by
        rw [inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64] at hmeas'' ⊢; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos, outPos, bits', hold8', len, idx', hereOff', rfl, rfl, rfl,
        (inffastLoop64Meas_eq b hrv'_agree (by omega) hbits'_lt64),
        hin_ge, hin_le, hout_ge, hout_le, hlen_ge, hlen_le, hbits'_root, hbits'_lt64,
        hhold8'_lt, hidx'_lt, hhereOff'_toInt, hrv'_here,
        (by rw [‹rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len)›]),
        (by omega), hmut_ob, hcb, hrv'_agree, hob1⟩⟩

theorem InffastRegs.lookup_LEN (rv : InffastRegs) : rv.toEnv.lookup "LEN" = none := rfl

theorem globalEnv_lookup_LEN {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    prog.globalEnv.lookup "LEN" = none := by
  rw [h.globalEnv_eq]; exact h.base.gEnv_lookup_none "LEN" (by decide)

theorem localEffect_inffast_trans {m1 m2 m3 : Mem} {os1 os2 os3 : OSState}
    {mr : List (BlockId × Nat × Nat)}
    (h12 : LocalEffect m1 m2 os1 os2 mr (fun _ => False) (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os2 os3 mr (fun _ => False) (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os1 os3 mr (fun _ => False) (fun _ => False) (fun _ => False) := by
  have hmono := (h12.trans h23).mono (mr2 := mr) (mb2 := fun _ => False) (a2 := fun _ => False)
    (fun x i hx => by rw [inMutRanges_append] at hx; rcases hx with h | h <;> exact h)
    (fun x hx => by rw [touchesBlock_append] at hx; rcases hx with h | h <;> exact h)
    (fun _ h => by rcases h with h1 | h1 | ⟨_, h1⟩ <;> exact h1)
    (fun _ h => by rcases h with ⟨h1, _⟩ | h1 <;> exact h1)
  rcases hmono with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, ?_, ?_, ?_, h6⟩
  · intro x hx1 hx2 hx3 hnf
    exact h3 x hx1 hx2 hx3 (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x blk hb htm hnf
    exact h4 x blk hb htm (fun hf => hnf (by rcases hf with h | ⟨h, _⟩ <;> exact h))
  · intro x hx
    exact h5 x (Or.inl hx)

theorem roByteBuf_of_localEffect_disjoint {m1 m2 : Mem} {os1 os2 : OSState}
    {mr : List (BlockId × Nat × Nat)} {b : BlockId} {lo hi : Nat}
    (hbuf : ROByteBuf m1 b lo hi)
    (heff : LocalEffect m1 m2 os1 os2 mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hnot : ¬ TouchesBlock mr b) :
    ROByteBuf m2 b lo hi := by
  rcases hbuf with ⟨blk, hb, h1, h2, h3⟩
  have heq := heff.2.2.1 b (by simp [hb]) hnot (by simp) (by simp)
  exact ROByteBuf.blocks_eq ⟨blk, hb, h1, h2, h3⟩ heq

theorem not_touches_inffastMutRanges {sb : BlockId} {soff : Int64}
    {ob : BlockId} {outOff0 : Int64} {outCap : Nat} {stBid x : BlockId}
    (h1 : x ≠ sb) (h2 : x ≠ ob) (h3 : x ≠ stBid) :
    ¬ TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) x := by
  simp only [TouchesBlock, inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨⟨_, _, _⟩, hmem, hb⟩
  rcases hmem with hr | hr | hr | hr | hr | hr <;> rw [hr] at hb
  · exact h1 hb.symm
  · exact h1 hb.symm
  · exact h1 hb.symm
  · exact h2 hb.symm
  · exact h3 hb.symm
  · exact h3 hb.symm

theorem bv_32_one_ne_zero : (1 : BitVec 32) ≠ 0 := by decide

theorem bv_i32_one_ne_zero : (1 : BitVec IntKind.i32.bits) ≠ 0 := by
  intro h; have h1 := congrArg BitVec.toNat h; simp [IntKind.bits] at h1

theorem inffastBlock42_afterLoop_vc
    {ctx : InffastCtx} (hall : InitLibzAllProps ctx.prog ctx.gEnv ctx.m0 ctx.os0)
    (userExt : ExtHandler)
    {rv0 : InffastRegs} {m0 : Mem}
    {strmVals0 stateVals0 : FieldVals}
    (hm0 : InffastMut ctx rv0 m0 ctx.osInit
      ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0 16200 strmVals0 stateVals0 false false)
    {rvPre : InffastRegs}
    (hrvPre : rvPre =
      { { { rv0 with last8 := .ptr ctx.ib (Int64.ofNat (ctx.inCap - 16)) }
          with end8 := .ptr ctx.ob (Int64.ofNat (ctx.outCap - 275)) }
          with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits ctx.hold0) })
    {retTy : CTy} {k : ContPost} {s1 : SymState}
    (hdone : Loop64Done ctx.prog { regs := rvPre.toEnv, stack := [], mem := m0, os := ctx.osInit } s1)
    (hk_leave : ∀ (rv' : InffastRegs) (m' : Mem) (inPos' outPos' bits' hold' mode' : Nat)
      (strmVals' stateVals' : FieldVals),
      InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' mode' strmVals' stateVals' true false →
      k.onGoto "leave" { regs := rv'.toEnv, stack := [], mem := m', os := ctx.osInit })
    (hk_fall : ∀ (rv' : InffastRegs) (m' : Mem) (inPos' outPos' bits' hold' : Nat)
      (strmVals' stateVals' : FieldVals),
      InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' 16200 strmVals' stateVals' true false →
      MemMutRange m0 m' ctx.ob ctx.outOff0.toInt.toNat ctx.outCap →
      inPos' ≤ ctx.inCap - 6 → outPos' < ctx.outCap - 257 →
      k.normal { regs := rv'.toEnv, stack := [], mem := m', os := ctx.osInit }) :
    vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs hall userExt).toContracts
      ctx.prog.globalEnv retTy k s1 (AnnStmt.ofCStmtList inffastBlock42AfterStmts) := by
  rcases hdone with ⟨b, rv, inPos, outPos, bits, hold8, mode, strmVals, stateVals,
    hs1_regs, hs1_stk, hs1_os, hin_div_lo, hin_cap6, hin_le, hout_ge, hout_le,
    hbits_lt64, hhold8_lt, hconserve, hmode, hmsg_ok, heff,
    hstrm, hstrm_state, hstate, hstate_mode, hstate_sane, hcb, hrv_agree, hmut_mode, hob1⟩
  rcases s1 with ⟨s1_regs, s1_stk, s1_mem, s1_os⟩
  dsimp only at hs1_regs hs1_stk hs1_os ⊢
  subst hs1_regs hs1_stk hs1_os
  have hrv0_eq : b.rv0.toEnv = rvPre.toEnv := b.hs0_regs.symm
  have hstrm_eq : b.rv0.strm = rvPre.strm := by
    have := congrArg (fun e : RegEnv => e.lookup "strm") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hst_eq : b.rv0.state = rvPre.state := by
    have := congrArg (fun e : RegEnv => e.lookup "state") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hin_eq : b.rv0.inPtr = rvPre.inPtr := by
    have := congrArg (fun e : RegEnv => e.lookup "in") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hlast_eq : b.rv0.lastPtr = rvPre.lastPtr := by
    have := congrArg (fun e : RegEnv => e.lookup "last") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hout_eq : b.rv0.outPtr = rvPre.outPtr := by
    have := congrArg (fun e : RegEnv => e.lookup "out") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hbeg_eq : b.rv0.begPtr = rvPre.begPtr := by
    have := congrArg (fun e : RegEnv => e.lookup "beg") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hend_eq : b.rv0.endPtr = rvPre.endPtr := by
    have := congrArg (fun e : RegEnv => e.lookup "end") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hbits_eq : b.rv0.bits = rvPre.bits := by
    have := congrArg (fun e : RegEnv => e.lookup "bits") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hpre_strm : rvPre.strm = rv0.strm := hrvPre ▸ rfl
  have hpre_st : rvPre.state = rv0.state := hrvPre ▸ rfl
  have hpre_in : rvPre.inPtr = rv0.inPtr := hrvPre ▸ rfl
  have hpre_last : rvPre.lastPtr = rv0.lastPtr := hrvPre ▸ rfl
  have hpre_out : rvPre.outPtr = rv0.outPtr := hrvPre ▸ rfl
  have hpre_beg : rvPre.begPtr = rv0.begPtr := hrvPre ▸ rfl
  have hpre_end : rvPre.endPtr = rv0.endPtr := hrvPre ▸ rfl
  have hpre_bits : rvPre.bits = rv0.bits := hrvPre ▸ rfl
  have hb_sb : b.sb = ctx.sb := by
    have h1 := congrArg (fun v => match v with | .ptr bid _ => bid | _ => 0) hstrm_eq
    simpa [b.hrv0_strm, hpre_strm, hm0.hrv_strm] using h1
  have hb_soff : b.soff = ctx.soff := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o | _ => 0) hstrm_eq
    simpa [b.hrv0_strm, hpre_strm, hm0.hrv_strm] using h1
  have hb_stBid : b.stBid = ctx.stBid := by
    have h1 := congrArg (fun v => match v with | .ptr bid _ => bid | _ => 0) hst_eq
    simpa [b.hrv0_state, hpre_st, hm0.hrv_state] using h1
  have hb_ib : b.ib = ctx.ib := by
    have h1 := congrArg (fun v => match v with | .ptr bid _ => bid | _ => 0) hin_eq
    simpa [b.hrv0_in, hpre_in, hm0.hrv_in] using h1
  have hinCap_lt63' : ctx.inCap < 2 ^ 63 := by
    rcases ctx.hin0_buf with ⟨blk_i, _, _, _, _⟩
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have houtCap_lt63' : ctx.outCap < 2 ^ 63 := by
    rcases ctx.hout0_buf with ⟨blk_o, _, _, _, _⟩
    have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hb_inOff0 : b.inOff0 = ctx.inOff0 := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o | _ => 0) hin_eq
    rw [b.hrv0_in, hpre_in, hm0.hrv_in] at h1
    dsimp only at h1
    rw [h1]
    apply int64_eq_of_toInt_eq
    have := ctx.hinOff0_nonneg; have := hm0.hin_bounds
    rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.hinOff0_nonneg]
  have hb_ob : b.ob = ctx.ob := by
    have h1 := congrArg (fun v => match v with | .ptr bid _ => bid | _ => 0) hout_eq
    simpa [b.hrv0_out, hpre_out, hm0.hrv_out] using h1
  have hb_outOff0 : b.outOff0 = ctx.outOff0 := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o | _ => 0) hout_eq
    rw [b.hrv0_out, hpre_out, hm0.hrv_out] at h1
    dsimp only at h1
    rw [h1]
    apply int64_eq_of_toInt_eq
    have := ctx.houtOff0_nonneg; have := hm0.hout_bounds
    rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.houtOff0_nonneg]
  rw [b.hrv0_last, hpre_last, hm0.hrv_last] at hlast_eq
  rw [b.hrv0_end, hpre_end, hm0.hrv_end] at hend_eq
  rw [b.hrv0_bits, hpre_bits, hm0.hrv_bits] at hbits_eq
  have hb_inCap : b.inCap = ctx.inCap := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o.toInt | _ => 0) hlast_eq
    dsimp only at h1
    have := b.hinCap_lt63; have := b.hin_16; have := ctx.hinCap
    have := ctx.hinOff0_nonneg; have := ctx.hin0; have := hm0.hin_bounds
    rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h1; omega
  have hb_outCap : b.outCap = ctx.outCap := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o.toInt | _ => 0) hend_eq
    dsimp only at h1
    have := b.houtCap_lt63; have := b.hout_275; have := ctx.outCap_eq
    have := ctx.houtOff0_nonneg; have := ctx.hout0_le; have := ctx.hout0
    rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h1; omega
  have hb_begPos : b.begPos = ctx.begPos := by
    have h1 := congrArg (fun v => match v with | .ptr _ o => o.toInt | _ => 0) hbeg_eq
    rw [b.hrv0_beg, hpre_beg, hm0.hrv_beg] at h1
    dsimp only at h1
    have := b.houtCap_lt63; have := b.hbeg_le; have := b.hout_275; have := ctx.outCap_eq
    have := ctx.begPos_le_outOff0; have := ctx.houtOff0_nonneg; have := ctx.hout0
    rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at h1; omega
  have hb_bits0 : b.bits0 = ctx.bits0 := by
    have h1 := congrArg (fun v => match v with | .int _ bv => bv.toNat | _ => 0) hbits_eq
    dsimp only at h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt (by have := b.hbits0; omega),
      Nat.mod_eq_of_lt (by have := ctx.hbits0; omega)] at h1
    exact h1
  have hback_eq : b.rv0.back = rvPre.back := by
    have := congrArg (fun e : RegEnv => e.lookup "back") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hpre_back : rvPre.back = rv0.back := hrvPre ▸ rfl
  have hctx_back_f : ctx.back = false := by
    have h1 := congrArg (fun v => match v with | .int _ bv => bv.toNat | _ => 99) hback_eq
    rw [b.hrv0_back, hpre_back, hm0.hrv_back] at h1
    dsimp only at h1
    cases hcbk : ctx.back
    · rfl
    · simp only [hcbk, ↓reduceIte, IntKind.bits] at h1
      cases h1
  rcases hrv_agree with ⟨hrv_strm, hrv_start, hrv_state, hrv_in, hrv_last, hrv_out, hrv_beg,
    hrv_end, hrv_wsize, hrv_whave, hrv_wnext, hrv_window, hrv_back, hrv_hold, hrv_bits,
    hrv_lcode, hrv_dcode, hrv_lmask, hrv_dmask, hrv_hold8, hrv_last8, hrv_end8⟩
  rw [hb_inOff0] at hin_div_lo
  rw [hb_inCap] at hin_cap6 hin_le
  rw [hb_outOff0] at hout_ge
  rw [hb_outCap] at hout_le
  rw [hb_inOff0, hb_bits0] at hconserve
  rw [hb_ob, hb_sb, hb_stBid] at hmsg_ok
  rw [hb_sb, hb_soff] at hstrm
  rw [hb_stBid] at hstrm_state hstate
  rw [hb_sb, hb_soff, hb_ob, hb_outOff0, hb_outCap, hb_stBid] at heff
  rw [hb_ob, hb_begPos, hb_outCap] at hcb
  rw [hb_ob, hb_outOff0] at hob1
  rw [hb_sb, hb_soff] at hrv_strm
  rw [hb_stBid] at hrv_state
  rw [hb_ib] at hrv_in
  rw [hb_ib, hb_inCap] at hrv_last
  rw [hb_ob] at hrv_out
  rw [hb_ob, hb_begPos] at hrv_beg
  rw [hb_ob, hb_outCap] at hrv_end
  have hstart_eq : b.rv0.start = rvPre.start := by
    have := congrArg (fun e : RegEnv => e.lookup "start") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hwsize_eq : b.rv0.wsize = rvPre.wsize := by
    have := congrArg (fun e : RegEnv => e.lookup "wsize") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hwhave_eq : b.rv0.whave = rvPre.whave := by
    have := congrArg (fun e : RegEnv => e.lookup "whave") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hwnext_eq : b.rv0.wnext = rvPre.wnext := by
    have := congrArg (fun e : RegEnv => e.lookup "wnext") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hwin_eq : b.rv0.window = rvPre.window := by
    have := congrArg (fun e : RegEnv => e.lookup "window") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hlcode_eq : b.rv0.lcode = rvPre.lcode := by
    have := congrArg (fun e : RegEnv => e.lookup "lcode") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hdcode_eq : b.rv0.dcode = rvPre.dcode := by
    have := congrArg (fun e : RegEnv => e.lookup "dcode") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hlmask_eq : b.rv0.lmask = rvPre.lmask := by
    have := congrArg (fun e : RegEnv => e.lookup "lmask") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hdmask_eq : b.rv0.dmask = rvPre.dmask := by
    have := congrArg (fun e : RegEnv => e.lookup "dmask") hrv0_eq; simpa [InffastRegs.toEnv] using this
  have hpre_start : rvPre.start = rv0.start := hrvPre ▸ rfl
  have hpre_wsize : rvPre.wsize = rv0.wsize := hrvPre ▸ rfl
  have hpre_whave : rvPre.whave = rv0.whave := hrvPre ▸ rfl
  have hpre_wnext : rvPre.wnext = rv0.wnext := hrvPre ▸ rfl
  have hpre_window : rvPre.window = rv0.window := hrvPre ▸ rfl
  have hpre_lcode : rvPre.lcode = rv0.lcode := hrvPre ▸ rfl
  have hpre_dcode : rvPre.dcode = rv0.dcode := hrvPre ▸ rfl
  have hpre_lmask : rvPre.lmask = rv0.lmask := hrvPre ▸ rfl
  have hpre_dmask : rvPre.dmask = rv0.dmask := hrvPre ▸ rfl
  rw [b.hrv0_start, hpre_start, hm0.hrv_start] at hstart_eq
  rw [b.hrv0_wsize, hpre_wsize, hm0.hrv_wsize] at hwsize_eq
  rw [b.hrv0_whave, hpre_whave, hm0.hrv_whave] at hwhave_eq
  rw [b.hrv0_wnext, hpre_wnext, hm0.hrv_wnext] at hwnext_eq
  rw [b.hrv0_window, hpre_window, hm0.hrv_window] at hwin_eq
  rw [b.hrv0_lcode, hpre_lcode, hm0.hrv_lcode] at hlcode_eq
  rw [b.hrv0_dcode, hpre_dcode, hm0.hrv_dcode] at hdcode_eq
  rw [b.hrv0_lmask, hpre_lmask, hm0.hrv_lmask] at hlmask_eq
  rw [b.hrv0_dmask, hpre_dmask, hm0.hrv_dmask] at hdmask_eq
  let len' := bits / 8
  let inPos' := inPos - len'
  let bits' := bits % 8
  let hold' := hold8 % (2 ^ bits')
  have hlen_lt8 : len' < 8 := by dsimp [len']; omega
  have hbits'_lt8 : bits' < 8 := Nat.mod_lt _ (by omega)
  have hinPos'_ge : ctx.inOff0.toInt.toNat ≤ inPos' := by dsimp [inPos', len']; omega
  have hinPos'_le6 : inPos' ≤ ctx.inCap - 6 := by dsimp [inPos', len']; omega
  have hinPos'_le : inPos' ≤ ctx.inCap := by omega
  have hhold'_lt : hold' < 2 ^ 64 := by
    have hpow : 2 ^ bits' ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : hold' < 2 ^ bits' := Nat.mod_lt hold8 (Nat.pow_pos (by omega))
    omega
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hinCap_lt63 : (ctx.inCap : Int) < 2 ^ 63 := by
    rcases ctx.hin0_buf with ⟨blk_i, _, _, _, _⟩
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have heff_total : LocalEffect ctx.mInit s1_mem ctx.osInit ctx.osInit
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    localEffect_inffast_trans hm0.heff heff
  have hin_buf : ROByteBuf s1_mem ctx.ib ctx.inOff0.toInt.toNat ctx.inCap :=
    roByteBuf_of_localEffect_disjoint ctx.hin0_buf heff_total
      (not_touches_inffastMutRanges ctx.hib_sb ctx.hib_ob ctx.hib_st)
  have hm_next_total : ctx.mInit.nextBlock ≤ s1_mem.nextBlock := heff_total.1
  dsimp only [inffastBlock42AfterStmts, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map]
  -- `[0]` `len = bits >> 3;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have h3 : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := rfl
  have hshr3_bv : (BitVec.ofNat IntKind.u32.bits bits >>> (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat) =
      BitVec.ofNat IntKind.u32.bits len' := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hbits_nat, h3, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      hu32_bits, Nat.mod_eq_of_lt (by omega)]; rfl
  refine ⟨⟨by rw [h3]; omega, by rw [h3]; omega⟩, ?_⟩
  rw [hshr3_bv]
  rw [InffastRegs.lookup_len]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_len]
  -- `[1]` `in -= len;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_in, hrv_in]; vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  rw [InffastRegs.lookup_in]; vc_unfold
  have hln_32 : (BitVec.ofNat IntKind.u32.bits len').toNat = len' := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hu32_bits]; omega)]
  have hin_sub := hin_buf.evalPtrSub_nat (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
    (el := .const_ (.int .u8)) (pos := inPos) (k := len')
    (int64_ofNat_toInt (by omega)) (by omega) (by omega) (by rw [CTy.unqual]; rfl)
  rw [vcBinary_ptr_sub_int]
  dsimp only [Sem.applyBinary, u8ConstPtrTy, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hin_sub' : Sem.evalPtrAdd zlibPointerConfig ctx.prog.tags s1_mem
      (.ptr ctx.ib (Int64.ofNat inPos)) (.const_ (.int .u8))
      (-(BitVec.ofNat IntKind.u32.bits len').toNat : Int) =
      some (.ptr ctx.ib (Int64.ofNat inPos')) := by
    rw [hln_32]
    have hof : Int64.ofInt ((Int64.ofNat inPos).toInt - (len' : Int)) = Int64.ofNat inPos' := by
      apply int64_eq_of_toInt_eq
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by omega),
        int64_ofNat_toInt (by omega)]
      omega
    rw [hof] at hin_sub; exact hin_sub
  rw [hin_sub']; dsimp only [Option.map_some]; vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro off' rfl
  simp only [InffastRegs.set_in]
  -- `[2]` `bits -= len << 3;`
  vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  have hshl3_bv : (BitVec.ofNat IntKind.u32.bits len' <<< (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat) =
      BitVec.ofNat IntKind.u32.bits (len' * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hln_32, h3, Nat.shiftLeft_eq, BitVec.toNat_ofNat, hu32_bits]; rfl
  refine ⟨⟨by rw [h3]; omega, by rw [h3]; omega⟩, ?_⟩
  rw [hshl3_bv]; vc_unfold
  refine ⟨rfl, ?_⟩; dsimp only [Sem.assignOpToBin?]; vc_unfold
  have hsub_bv : BitVec.ofNat IntKind.u32.bits bits - BitVec.ofNat IntKind.u32.bits (len' * 8) =
      BitVec.ofNat IntKind.u32.bits bits' := by
    apply BitVec.eq_of_toNat_eq
    simp [bits', len', hu32_bits, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : len' * 8 < 2 ^ 32)]
    omega
  rw [hsub_bv]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  simp only [InffastRegs.set_bits]
  -- `[3]` `hold = (unsigned long)(hold8 & ((1U << bits) - 1));`
  vc_unfold
  rw [InffastRegs.lookup_hold]; vc_unfold
  rw [InffastRegs.lookup_hold8, hrv_hold8]; vc_unfold
  rw [InffastRegs.lookup_bits]; vc_unfold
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
  rw [h1u_bv]; vc_unfold
  rw [hsub1_bv]
  have hand_bv : BitVec.ofNat IntKind.u64.bits hold8 &&&
        BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u32.bits (2 ^ bits' - 1)).toNat =
      BitVec.ofNat IntKind.u64.bits hold' := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, hu32_bits, hu64_bits, Nat.mod_eq_of_lt hhold8_lt,
      Nat.mod_eq_of_lt (by omega : 2 ^ bits' - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 2 ^ bits' - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod, hold', Nat.mod_eq_of_lt hhold'_lt]
  rw [hand_bv]; vc_unfold
  refine ⟨rfl, ?_⟩
  rw [vcCast_u64_u64]
  dsimp only [ValScalarTyped, vcBindVal]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  simp only [InffastRegs.set_hold]
  let rv' : InffastRegs :=
    { { { { rv with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
          with inPtr := .ptr ctx.ib (Int64.ofNat inPos') }
          with bits := .int .u32 (BitVec.ofNat 32 bits') }
          with hold := .int .u64 (BitVec.ofNat 64 hold') }
  have hcon' : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (ctx.inOff0.toInt : Int) - (ctx.bits0 : Int) + (if true = true then 1 else 0) := by
    simp only [↓reduceIte]
    have hmod : bits = 8 * (bits / 8) + bits % 8 := (Nat.div_add_mod bits 8).symm
    omega
  have hback_win' : ctx.back = true → ctx.whave = ctx.wsize →
      ROByteBuf s1_mem ctx.ob ctx.begPos (ctx.begPos + ctx.wsize) :=
    fun hb => False.elim (by rw [hctx_back_f] at hb; cases hb)
  have hwin_buf' : ctx.back = false → ∀ wb, ctx.winBid? = some (wb, 0) → 0 < ctx.whave →
      ROByteBuf s1_mem wb 0 ctx.whave := fun _ wb hwb hwh => by
    have hwb0 := hm0.hwin_buf hctx_back_f wb hwb hwh
    refine roByteBuf_of_localEffect_disjoint hwb0 heff ?_
    rcases ctx.hback_spec.1 hctx_back_f with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb_eq, hwb_st, hwb_ob, _, hwb_sb, _⟩
    · omega
    · rw [hwb] at hwb_eq; cases hwb_eq
      exact not_touches_inffastMutRanges hwb_sb hwb_ob hwb_st
  have hm' : InffastMut ctx rv' s1_mem ctx.osInit inPos' outPos bits' hold' mode
      strmVals stateVals true false :=
    { hm_next := hm_next_total
      hos := rfl
      heff := heff_total
      hin_bounds := ⟨hinPos'_ge, hinPos'_le⟩
      hout_bounds := ⟨hout_ge, hout_le⟩
      hbits_bound := by simp only [Bool.false_eq_true, ↓reduceIte]; omega
      hhold_bound := hhold'_lt
      hconserve := hcon'
      hmode := hmode
      hmsg_ok := ⟨fun hb => by
          obtain ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, a10⟩ := hmsg_ok.1 hb
          exact ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, Nat.le_trans hm0.hm_next a10⟩,
        fun hne =>
        (readField?_blocks_eq_same (hmsg_ok.2 hne)).trans (hm0.hmsg_ok.2 (by decide))⟩
      hob_same := fun h => (hob1 h).trans (hm0.hob_same rfl)
      hstrm := hstrm
      hstrm_state := hstrm_state
      hstate := hstate
      hstate_mode := hstate_mode
      hstate_sane := hstate_sane
      hin_buf := hin_buf
      hout_buf := hcb
      hback_win := hback_win'
      hwin_buf := hwin_buf'
      hrv_strm := hrv_strm
      hrv_start := hrv_start.trans hstart_eq
      hrv_state := hrv_state
      hrv_in := rfl
      hrv_last := hrv_last
      hrv_out := hrv_out
      hrv_beg := hrv_beg
      hrv_end := hrv_end
      hrv_wsize := hrv_wsize.trans hwsize_eq
      hrv_whave := hrv_whave.trans hwhave_eq
      hrv_wnext := hrv_wnext.trans hwnext_eq
      hrv_window := hrv_window.trans hwin_eq
      hrv_back := by rw [hctx_back_f]; exact hrv_back
      hrv_hold := fun _ => rfl
      hrv_hold8 := fun h => by cases h
      hrv_bits := rfl
      hrv_lcode := hrv_lcode.trans hlcode_eq
      hrv_dcode := hrv_dcode.trans hdcode_eq
      hrv_lmask := hrv_lmask.trans hlmask_eq
      hrv_dmask := hrv_dmask.trans hdmask_eq
      hrv_last8 := fun h => by cases h
      hrv_end8 := fun h => by cases h }
  -- `[4]` `if (state->mode != LEN || out >= end) goto leave;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_var_structAt
    (mv := []) (mh := [])
    (pty := infStatePtrTy) (sty := .structTy "inflate_state")
    (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩)
    (hx := ?_)
    (hpty := rfl) (hnmv := by simp) (hptr := rfl) (hu := rfl)
    (hs := hstate) (hf := rfl) (hnonAgg := rfl) (hmh := by simp) (hv := hstate_mode) ?_
  · change rv'.toEnv.lookup "state" = some (.ptr ctx.stBid 0, infStatePtrTy)
    rw [InffastRegs.lookup_state, hrv_state]
  rw [vcExprR_var_mk, InffastRegs.lookup_LEN, vcVarCont_none]
  dsimp only [List.lookup]
  rw [globalEnv_lookup_LEN hall, enumConst_LEN_ctx ctx.htags]
  dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
  refine ⟨trivial, ?_⟩
  rcases hmode with rfl | rfl | rfl
  · rw [show (vcIntBinOp .ne .u32 (BitVec.ofNat 32 16200) .i32
        (BitVec.ofInt IntKind.i32.bits 16200)).2.1 = .int .i32 0 by decide]
    simp only [vcBranch_int]
    refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_out, hrv_out]
    dsimp only [vcVarCont_some]
    simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_var_mk, InffastRegs.lookup_end, hrv_end]
    dsimp only [vcVarCont_some]
    simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    have hcb_copy : CursorBuf s1_mem ctx.ob ctx.begPos outPos ctx.outCap := hcb
    obtain ⟨blk_o, hbo_blk, _, _, _, hbo_sz, _⟩ := hcb_copy
    have houtCap_lt63 : ctx.outCap < 2 ^ 63 := by
      have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hout_64 : (Int64.ofNat outPos).toInt = outPos :=
      int64_ofNat_toInt (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hout_le houtCap_lt63))
    have hend_64 : (Int64.ofNat (ctx.outCap - 257)).toInt = ((ctx.outCap - 257 : Nat) : Int) :=
      int64_ofNat_toInt (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) houtCap_lt63))
    rw [vcBinary_ptr_ptr_ge]
    simp only [Sem.applyBinary, CTy.isPtr]
    rw [CursorBuf.evalPtrCmp_ge hcb hout_64 hend_64 hout_le (by omega)]
    dsimp only [Option.map]
    let rv'' : InffastRegs :=
      { { { rv' with outPtr := .ptr ctx.ob (Int64.ofNat outPos) }
          with endPtr := .ptr ctx.ob (Int64.ofNat (ctx.outCap - 257)) }
          with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8) }
    have hm'' : InffastMut ctx rv'' s1_mem ctx.osInit inPos' outPos bits' hold' 16200
        strmVals stateVals true false :=
      { hm' with
        hrv_out := rfl
        hrv_end := rfl
        hrv_hold8 := fun h => by cases h }
    by_cases hout_ge_end : ctx.outCap - 257 ≤ outPos
    · simp only [hout_ge_end, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
      rw [vcStmtGen_gotoStmt_mk]
      exact hk_leave rv'' s1_mem inPos' outPos bits' hold' 16200 strmVals stateVals hm''
    · simp only [hout_ge_end, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      have hmut_ctx : MemMutRange m0 s1_mem ctx.ob ctx.outOff0.toInt.toNat ctx.outCap := by
        simpa [hb_ob, hb_outOff0, hb_outCap] using hmut_mode rfl
      exact hk_fall rv'' s1_mem inPos' outPos bits' hold' strmVals stateVals hm'' hmut_ctx
        hinPos'_le6 (by omega)
  · rw [show (vcIntBinOp .ne .u32 (BitVec.ofNat 32 16191) .i32
        (BitVec.ofInt IntKind.i32.bits 16200)).2.1 = .int .i32 1 by decide]
    simp only [vcBranch_int]
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
    rw [vcStmtGen_gotoStmt_mk]
    let rv'' : InffastRegs := { rv' with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8) }
    have hm'' : InffastMut ctx rv'' s1_mem ctx.osInit inPos' outPos bits' hold' 16191
        strmVals stateVals true false :=
      { hm' with hrv_hold8 := fun h => by cases h }
    exact hk_leave rv'' s1_mem inPos' outPos bits' hold' 16191 strmVals stateVals hm''
  · rw [show (vcIntBinOp .ne .u32 (BitVec.ofNat 32 16209) .i32
        (BitVec.ofInt IntKind.i32.bits 16200)).2.1 = .int .i32 1 by decide]
    simp only [vcBranch_int]
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
    rw [vcStmtGen_gotoStmt_mk]
    let rv'' : InffastRegs := { rv' with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits hold8) }
    have hm'' : InffastMut ctx rv'' s1_mem ctx.osInit inPos' outPos bits' hold' 16209
        strmVals stateVals true false :=
      { hm' with hrv_hold8 := fun h => by cases h }
    exact hk_leave rv'' s1_mem inPos' outPos bits' hold' 16209 strmVals stateVals hm''

theorem inffastBlock42_vc
    {ctx : InffastCtx} (hall : InitLibzAllProps ctx.prog ctx.gEnv ctx.m0 ctx.os0)
    (userExt : ExtHandler)
    (init : InffastInitState ctx) {rv : InffastRegs}
    (hm0 : InffastMut ctx rv ctx.mInit ctx.osInit
      ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0 16200
      init.strmVals init.stateVals false false)
    {retTy : CTy} {k : ContPost}
    (hk_leave : ∀ (rv' : InffastRegs) (m' : Mem) (inPos' outPos' bits' hold' mode' : Nat)
      (strmVals' stateVals' : FieldVals),
      InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' mode' strmVals' stateVals' true false →
      k.onGoto "leave" { regs := rv'.toEnv, stack := [], mem := m', os := ctx.osInit })
    (hk_norm : ∀ (rv' : InffastRegs) (m' : Mem) (inPos' outPos' bits' hold' : Nat)
      (strmVals' stateVals' : FieldVals) (madeProg : Bool),
      InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' 16200 strmVals' stateVals'
        madeProg false →
      MemMutRange ctx.mInit m' ctx.ob ctx.outOff0.toInt.toNat ctx.outCap →
      inPos' ≤ ctx.inCap - 6 → outPos' < ctx.outCap - 257 →
      k.normal { regs := rv'.toEnv, stack := [], mem := m', os := ctx.osInit }) :
    vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs hall userExt).toContracts
      ctx.prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit }
      (inffastBlock42Ann ctx.prog) := by
  have hstrm := init.hstrm
  have hfv_avin := init.hstrm_avail_in
  have hfv_avout := init.hstrm_avail_out
  have htags := ctx.htags
  dsimp only [inffastBlock42Ann, inffastBlock42Guard]
  rw [vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_unary_mk, vcExprR_var_mk,
    InffastRegs.lookup_back, hm0.hrv_back]
  dsimp only [vcVarCont_some, vcUnary]
  refine ⟨rfl, ?_⟩
  have hin_le6_init : ctx.inOff0.toInt.toNat ≤ ctx.inCap - 6 := by
    have := ctx.hin0; have := ctx.hinCap; have := ctx.hinOff0_nonneg; omega
  have hout_lt257_init : ctx.outOff0.toInt.toNat < ctx.outCap - 257 := by
    have := ctx.hout0; have := ctx.outCap_eq; have := ctx.houtOff0_nonneg; omega
  by_cases hback : ctx.back = true
  · have hnot1 : vcIntUnOp .logNot .i32 (1 : BitVec IntKind.i32.bits) =
        (True, .int .i32 0, .int .i32) := by
      simp [vcIntUnOp, IntKind.bits]
    simp only [hback, ↓reduceIte, val_int_ne_undef, List.not_mem_nil, not_false_eq_true,
      hnot1, true_and, vcBranch_int]
    refine ⟨fun hnz => False.elim (hnz (by decide)), fun _ => ?_⟩
    refine ⟨fun hnz => False.elim (hnz (by decide)), fun _ => ?_⟩
    refine ⟨fun hnz => False.elim (hnz (by decide)), fun _ => ?_⟩
    exact hk_norm rv ctx.mInit ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0
      init.strmVals init.stateVals false hm0 (MemMutRange.refl _ _ _ _) hin_le6_init hout_lt257_init
  · have hback_f : ctx.back = false := Bool.eq_false_iff.mpr hback
    have hnot0 : vcIntUnOp .logNot .i32 (0 : BitVec IntKind.i32.bits) =
        (True, .int .i32 1, .int .i32) := by
      simp [vcIntUnOp, IntKind.bits]
    simp only [hback_f, Bool.false_eq_true, ↓reduceIte, val_int_ne_undef, List.not_mem_nil,
      not_false_eq_true, hnot0, true_and, vcBranch_int]
    refine ⟨fun _ => ?_, fun h0 => False.elim (h0 (by decide))⟩
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_var_structAt
      (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
      (hx := by rw [InffastRegs.lookup_strm, hm0.hrv_strm])
      (hpty := rfl) (hnmv := by simp) (hptr := rfl) (hu := rfl)
      (hs := hstrm)
      (hf := rfl)
      (hnonAgg := rfl) (hmh := by simp) (hv := hfv_avin) ?_
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
    refine ⟨trivial, ?_⟩
    unfold vcIntBinOp
    rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
    dsimp only [valIntNum, IntKind.bits, IntKind.signed]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ctx.hin0_u32]
    rw [show (BitVec.ofInt 32 (↑ctx.availIn0 : Int)).toNat = ctx.availIn0 by
      change (BitVec.ofNat 32 ctx.availIn0).toNat = ctx.availIn0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ctx.hin0_u32]]
    rw [show (BitVec.ofInt 32 (BitVec.ofInt 32 16).toInt).toNat = 16 from rfl]
    by_cases h16 : 16 ≤ ctx.availIn0
    · rw [show Sem.cmpOrd .ge (↑ctx.availIn0) (↑(16 : Nat)) = true from by
        simp [Sem.cmpOrd]; omega]
      simp only [↓reduceIte, vcBranch_int]
      have hin16 : 16 ≤ ctx.availIn0 := h16
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
      rw [vcExprR_binary_mk]
      refine vcExprR_arrow_var_structAt
        (s := { regs := rv.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit })
        (mv := []) (mh := []) (pty := strmParamTy)
        (sty := .typedef "z_stream" (.structTy "z_stream_s"))
        (fd := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
        (hx := by dsimp; exact congrArg (fun x => some (x, strmParamTy)) hm0.hrv_strm)
        (hpty := rfl) (hnmv := by simp) (hptr := rfl) (hu := rfl)
        (hs := hstrm)
        (hf := rfl)
        (hnonAgg := rfl) (hmh := by simp) (hv := hfv_avout) ?_
      rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
      have hadd1_ok : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 2) .i32
            (BitVec.ofInt IntKind.i32.bits 258)).1 := by
        unfold vcIntBinOp
        dsimp only [valIntNum, IntKind.usualArith, IntKind.bits, IntKind.signed, IntKind.inRange]
        decide
      have hadd1_v1 : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 2) .i32
            (BitVec.ofInt IntKind.i32.bits 258)).2.1 =
          .int .i32 (BitVec.ofInt IntKind.i32.bits 260) := by decide
      have hadd1_v2 : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 2) .i32
            (BitVec.ofInt IntKind.i32.bits 258)).2.2 =
          .int .i32 := rfl
      refine ⟨hadd1_ok, ?_⟩
      rw [hadd1_v1, hadd1_v2]
      rw [vcExprR_lit_mk]
      dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
      have hadd2_ok : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 260) .i32
            (BitVec.ofInt IntKind.i32.bits 15)).1 := by
        unfold vcIntBinOp
        dsimp only [valIntNum, IntKind.usualArith, IntKind.bits, IntKind.signed, IntKind.inRange]
        decide
      have hadd2_v1 : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 260) .i32
            (BitVec.ofInt IntKind.i32.bits 15)).2.1 =
          .int .i32 (BitVec.ofInt IntKind.i32.bits 275) := by decide
      have hadd2_v2 : (vcIntBinOp .add .i32 (BitVec.ofInt IntKind.i32.bits 260) .i32
            (BitVec.ofInt IntKind.i32.bits 15)).2.2 =
          .int .i32 := rfl
      refine ⟨hadd2_ok, ?_⟩
      rw [hadd2_v1, hadd2_v2]
      dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
      refine ⟨trivial, ?_⟩
      have havout_u32 : ctx.availOut0 < 2 ^ 32 := by have := ctx.hout0_le; have := ctx.hstart_u32; omega
      unfold vcIntBinOp
      rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
      dsimp only [valIntNum, IntKind.bits, IntKind.signed]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt havout_u32]
      rw [show (BitVec.ofInt 32 (↑ctx.availOut0 : Int)).toNat = ctx.availOut0 by
        change (BitVec.ofNat 32 ctx.availOut0).toNat = ctx.availOut0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt havout_u32]]
      rw [show (BitVec.ofInt 32 (BitVec.ofInt 32 275).toInt).toNat = 275 from rfl]
      by_cases hout275 : 275 ≤ ctx.availOut0
      · rw [show Sem.cmpOrd .ge (↑ctx.availOut0) (↑(275 : Nat)) = true from by
          simp [Sem.cmpOrd]; omega]
        simp only [↓reduceIte, vcBranch_int]
        refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
        refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_i32_one_ne_zero)⟩
        dsimp only [inffastBlock42PreStmts, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
          AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map, List.append]
        simp only [List.cons_append, List.nil_append]
        rw [vcStmtGen_block_cons_mk]
        rcases ctx.hin0_buf with ⟨blk_i, hbi_blk, _, _, _⟩
        rcases ctx.hout0_buf with ⟨blk_o, hbo_blk, _, _, _, _, _⟩
        -- `[0]` `last8 = in + (strm->avail_in - 16);`
        have hfv_avin' : init.strmVals "avail_in" =
            some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.availIn0)) := hfv_avin
        have hfv_avout' : init.strmVals "avail_out" =
            some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.availOut0)) := hfv_avout
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
        rw [InffastRegs.lookup_last8]; vc_unfold_to_loop
        rw [InffastRegs.lookup_in, hm0.hrv_in]; vc_unfold_to_loop
        refine vcExprR_arrow_var_structAt
          (s := { regs := rv.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit })
          (mv := []) (mh := []) (pty := strmParamTy)
          (sty := .typedef "z_stream" (.structTy "z_stream_s"))
          (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
          (hx := by dsimp; exact congrArg (fun x => some (x, strmParamTy)) hm0.hrv_strm)
          (hpty := rfl) (hnmv := by simp) (hptr := rfl) (hu := rfl)
          (hs := hstrm) (hf := rfl) (hnonAgg := rfl) (hmh := by simp) (hv := hfv_avin') ?_
        vc_unfold
        have hin0_off_eq : Int64.ofNat ctx.inOff0.toInt.toNat = ctx.inOff0 := by
          apply int64_eq_of_toInt_eq
          have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this
          rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.hinOff0_nonneg]
        rw [bv_sub_u32_i32 ctx.availIn0 16 (by decide) (by decide) hin16 ctx.hin0_u32]
        rw [show Int.toNat 16 = 16 from rfl, hin0_off_eq]
        rw [applyBinary_ptr_add_u32 (off := ctx.inOff0) (k := ctx.availIn0 - 16)
          rfl rfl rfl hbi_blk ctx.hinOff0_nonneg
          (by have := ctx.hinCap; omega) (by have := ctx.hin0_u32; omega)]
        vc_unfold
        rw [InffastRegs.lookup_last8]; vc_unfold
        refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro off' rfl
        rw [InffastRegs.set_last8]
        -- `[1]` `end8 = out + (strm->avail_out - (2 + 258 + 15));`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
        rw [InffastRegs.lookup_end8]; vc_unfold_to_loop
        rw [InffastRegs.lookup_out, hm0.hrv_out]; vc_unfold_to_loop
        refine vcExprR_arrow_var_structAt
          (mv := []) (mh := []) (pty := strmParamTy)
          (sty := .typedef "z_stream" (.structTy "z_stream_s"))
          (fd := ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
          (hx := ?_)
          (hpty := rfl) (hnmv := by simp) (hptr := rfl) (hu := rfl)
          (hs := hstrm) (hf := rfl) (hnonAgg := rfl) (hmh := by simp) (hv := hfv_avout') ?_
        · dsimp only; rw [InffastRegs.lookup_strm]; exact congrArg (fun x => some (x, strmParamTy)) hm0.hrv_strm
        rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
        dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
        refine ⟨hadd1_ok, ?_⟩; rw [hadd1_v1, hadd1_v2]
        rw [vcExprR_lit_mk]
        dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual]
        refine ⟨hadd2_ok, ?_⟩; rw [hadd2_v1, hadd2_v2]
        vc_unfold
        have hsub_avout : vcIntBinOp .sub .u32 (BitVec.ofNat IntKind.u32.bits ctx.availOut0)
            .i32 (BitVec.ofInt IntKind.i32.bits 275) =
            (True, .int .u32 (BitVec.ofNat IntKind.u32.bits (ctx.availOut0 - 275)), .int .u32) := by
          have havout_u32 : ctx.availOut0 < 2 ^ 32 := by have := ctx.hout0_le; have := ctx.hstart_u32; omega
          unfold vcIntBinOp
          rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
          dsimp only [valIntNum, IntKind.signed]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (BitVec.ofNat IntKind.u32.bits ctx.availOut0).toNat = ctx.availOut0 from by
                rw [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt havout_u32],
              show (BitVec.ofInt IntKind.u32.bits ↑ctx.availOut0) =
                BitVec.ofNat IntKind.u32.bits ctx.availOut0 from rfl,
              bv_sub_u32_i32 ctx.availOut0 275 (by decide) (by decide) hout275 havout_u32,
              show Int.toNat 275 = 275 from rfl]
          exact Prod.ext (propext ⟨fun _ => trivial, fun _ h => False.elim h⟩) rfl
        rw [hsub_avout]
        dsimp only
        refine ⟨trivial, ?_⟩
        have hout0_off_eq : Int64.ofNat ctx.outOff0.toInt.toNat = ctx.outOff0 := by
          apply int64_eq_of_toInt_eq
          have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this
          rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.houtOff0_nonneg]
        rw [hout0_off_eq]
        rw [applyBinary_ptr_add_u32 (off := ctx.outOff0) (k := ctx.availOut0 - 275)
          rfl rfl rfl hbo_blk ctx.houtOff0_nonneg
          (by have := ctx.outCap_eq; omega) (by have := ctx.hout0_le; have := ctx.hstart_u32; omega)]
        vc_unfold
        rw [InffastRegs.lookup_end8]; vc_unfold
        refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro off' rfl
        rw [InffastRegs.set_end8]
        -- `[2]` `hold8 = hold;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
        rw [InffastRegs.lookup_hold8]; vc_unfold
        rw [InffastRegs.lookup_hold, hm0.hrv_hold rfl]; vc_unfold
        rw [InffastRegs.lookup_hold8]; vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_hold8]
        dsimp only
        let rv0' : InffastRegs := { rv with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits ctx.hold0) }
        have hm0' : InffastMut ctx rv0' ctx.mInit ctx.osInit
            ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0 16200
            init.strmVals init.stateVals false false :=
          { hm0 with
            hrv_hold := fun _ => rfl }
        let rvPre : InffastRegs :=
          { { { rv0' with last8 := .ptr ctx.ib (Int64.ofNat (ctx.inCap - 16)) }
              with end8 := .ptr ctx.ob (Int64.ofNat (ctx.outCap - 275)) }
              with hold8 := .int .u64 (BitVec.ofNat IntKind.u64.bits ctx.hold0) }
        have hout_rv : Val.ptr ctx.ob ctx.outOff0 = rv.outPtr :=
          (hm0.hrv_out.trans (congrArg (Val.ptr ctx.ob) hout0_off_eq)).symm
        have hlast8_eq : Int64.ofInt (ctx.inOff0.toInt + ((ctx.availIn0 - 16 : Nat) : Int)) =
            Int64.ofNat (ctx.inCap - 16) := by
          apply int64_eq_of_toInt_eq
          have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this
          have := ctx.hinOff0_nonneg; have := ctx.hinCap
          rw [int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
          omega
        have hend8_eq : Int64.ofInt (ctx.outOff0.toInt + ((ctx.availOut0 - 275 : Nat) : Int)) =
            Int64.ofNat (ctx.outCap - 275) := by
          apply int64_eq_of_toInt_eq
          have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this
          have := ctx.houtOff0_nonneg; have := ctx.houtCap; have := ctx.outCap_eq
          rw [int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
          omega
        rw [hout_rv, hlast8_eq, hend8_eq]
        have hin_16 : 16 ≤ ctx.inCap - ctx.inOff0.toInt.toNat := by
          have := ctx.hinCap; have := ctx.hinOff0_nonneg; omega
        have hout_275 : 275 ≤ ctx.outCap - ctx.outOff0.toInt.toNat := by
          have := ctx.houtOff0_nonneg; have := ctx.outCap_eq; omega
        have houtCap_diff : ctx.outCap - ctx.begPos = ctx.start.toNat := by
          have := ctx.outCap_eq; have := ctx.houtOff0_eq; have := ctx.hout0_le; omega
        have hinCap_lt63 : ctx.inCap < 2 ^ 63 := by
          rcases ctx.hin0_buf with ⟨blk_i, _, _, _, _⟩
          have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
        have houtCap_lt63 : ctx.outCap < 2 ^ 63 := by
          rcases ctx.hout0_buf with ⟨blk_o, _, _, _, _⟩
          have := blk_o.sizeLt; rw [ptrDiffLimit_val] at this; omega
        have hlmask_rv : rvPre.lmask = .int .u32 ctx.lmask := by
          simpa [rvPre] using hm0.hrv_lmask
        have hdmask_rv : rvPre.dmask = .int .u32 ctx.distmask := by
          simpa [rvPre] using hm0.hrv_dmask
        let sPre : SymState := { regs := rvPre.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit }
        let b : Loop64Base ctx.prog sPre :=
          { sb := ctx.sb
            stBid := ctx.stBid
            ob := ctx.ob
            ib := ctx.ib
            soff := ctx.soff
            inOff0 := ctx.inOff0
            outOff0 := ctx.outOff0
            begPos := ctx.begPos
            inCap := ctx.inCap
            outCap := ctx.outCap
            bits0 := ctx.bits0
            start := ctx.start
            wsize := ctx.wsize
            whave := ctx.whave
            wnext := ctx.wnext
            winVal := ctx.winVal
            winBid? := ctx.winBid?
            lcodeVal := ctx.lcodeVal
            dcodeVal := ctx.dcodeVal
            lcBid := ctx.lcBid
            dcBid := ctx.dcBid
            lcOff := ctx.lcOff
            dcOff := ctx.dcOff
            lenbits := ctx.lenbits
            distbits := ctx.distbits
            lcnt := ctx.lcnt
            dcnt := ctx.dcnt
            lmask := ctx.lmask
            distmask := ctx.distmask
            rv0 := rvPre
            strmVals0 := init.strmVals
            stateVals0 := init.stateVals
            htags := ctx.htags
            hs0_regs := rfl
            hs0_stack := rfl
            hin_16 := hin_16
            hout_275 := hout_275
            hinOff0_nonneg := ctx.hinOff0_nonneg
            houtOff0_nonneg := ctx.houtOff0_nonneg
            hbeg_le := ctx.begPos_le_outOff0
            houtCap_diff := houtCap_diff
            hstart_u32 := ctx.hstart_u32
            hinCap_lt63 := hinCap_lt63
            houtCap_lt63 := houtCap_lt63
            hbits0 := ctx.hbits0
            hob_st := ctx.hob_st
            hob_sb := ctx.hob_sb
            hsb_st := ctx.hsb_st
            hib_st := ctx.hib_st
            hib_sb := ctx.hib_sb
            hib_ob := ctx.hib_ob
            hwsize_u32 := ctx.hwsize_u32
            hwsize_le := ctx.hwsize_le
            hwhave_u32 := ctx.hwhave_u32
            hwnext_u32 := ctx.hwnext_u32
            hlcodeVal := ctx.hlcodeVal
            hdcodeVal := ctx.hdcodeVal
            hlc_ne_ob := ctx.hlc_ne_ob
            hdc_ne_ob := ctx.hdc_ne_ob
            hlbits := ctx.hlbits
            hdbits := ctx.hdbits
            hlmask := ctx.hlmask
            hdmask := ctx.hdmask
            hlc0 := ctx.hlc
            hdc0 := ctx.hdc
            hstrm0 := init.hstrm
            hstrm0_state := init.hstrm_state
            hstate0 := init.hstate
            hstate0_mode := init.hstate_mode
            hstate0_sane := init.hstate_sane
            hin0_buf := ctx.hin0_buf
            hout0_buf := ctx.hout0_buf
            hwin0 := ctx.hback_spec.1 hback_f
            hrv0_strm := hm0.hrv_strm
            hrv0_start := hm0.hrv_start
            hrv0_state := hm0.hrv_state
            hrv0_in := hm0.hrv_in.trans (congrArg (Val.ptr ctx.ib) hin0_off_eq)
            hrv0_last := hm0.hrv_last
            hrv0_out := hm0.hrv_out.trans (congrArg (Val.ptr ctx.ob) hout0_off_eq)
            hrv0_beg := hm0.hrv_beg
            hrv0_end := hm0.hrv_end
            hrv0_wsize := hm0.hrv_wsize
            hrv0_whave := hm0.hrv_whave
            hrv0_wnext := hm0.hrv_wnext
            hrv0_window := hm0.hrv_window
            hrv0_back := by rw [hm0.hrv_back, hback_f]; rfl
            hrv0_bits := hm0.hrv_bits
            hrv0_lcode := hm0.hrv_lcode
            hrv0_dcode := hm0.hrv_dcode
            hrv0_lmask := hlmask_rv
            hrv0_dmask := hdmask_rv
            hrv0_last8 := rfl
            hrv0_end8 := rfl }
        have hagree0 : Loop64RegsAgree b rvPre ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat
            ctx.bits0 ctx.hold0 :=
          ⟨hm0.hrv_strm, hm0.hrv_start, hm0.hrv_state, hm0.hrv_in, hm0.hrv_last, hm0.hrv_out,
            hm0.hrv_beg, hm0.hrv_end, hm0.hrv_wsize, hm0.hrv_whave, hm0.hrv_wnext, hm0.hrv_window,
            (by rw [hm0.hrv_back, hback_f]; rfl), rfl, hm0.hrv_bits, hm0.hrv_lcode, hm0.hrv_dcode,
            hlmask_rv, hdmask_rv, rfl, rfl, rfl⟩
        have hinv0 : Loop64Inv ctx.prog sPre (inffastLoop64Meas sPre) sPre :=
          ⟨b, rvPre, ctx.inOff0.toInt.toNat, ctx.outOff0.toInt.toNat, ctx.bits0, ctx.hold0,
            rfl, rfl, rfl,
            (inffastLoop64Meas_eq b hagree0 (by dsimp only [b]; omega) (by have := ctx.hbits0; omega)),
            Nat.le_refl _, (by dsimp only [b]; omega), Nat.le_refl _, (by dsimp only [b]; omega),
            (by have := ctx.hbits0; omega),
            ctx.hhold0_lt,
            (by dsimp only [b]; rw [Int.toNat_of_nonneg ctx.hinOff0_nonneg]; exact Int.le_refl _),
            MemMutRange.refl ctx.mInit ctx.ob ctx.outOff0.toInt.toNat ctx.outCap,
            ctx.hout0_buf, hagree0, fun _ => rfl⟩
        -- `[3]` `do { ... } while (...)`
        have hafter_cons : AnnStmt.ofCStmtListWithStack [] inffastBlock42AfterStmts =
            AnnStmt.ofCStmt (inffastBlock42AfterStmts[0]) ::
              AnnStmt.ofCStmtListWithStack [] (inffastBlock42AfterStmts.drop 1) := rfl
        rw [hafter_cons, vcStmtListGen_cons_mk]
        change vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs hall userExt).toContracts
            ctx.prog.globalEnv retTy _ sPre (inffastLoop64Ann ctx.prog)
        refine inffast_loop64_vc hall userExt hinv0 ?_
        · intro s_done hdone
          rw [← hafter_cons]
          refine inffastBlock42_afterLoop_vc hall userExt hm0' rfl hdone ?_ ?_
          · intro rv' m' inPos' outPos' bits' hold' mode' strmVals' stateVals' hm'
            dsimp only
            rw [show List.length rv.toEnv = 27 from rfl,
                exitBlock_inffastRegs rv' 27 0 rfl rfl m' ctx.osInit]
            exact hk_leave rv' m' inPos' outPos' bits' hold' mode' strmVals' stateVals' hm'
          · intro rv' m' inPos' outPos' bits' hold' strmVals' stateVals' hm' hmut' hin_le6 hout_lt257
            dsimp only
            rw [show List.length rv.toEnv = 27 from rfl,
                exitBlock_inffastRegs rv' 27 0 rfl rfl m' ctx.osInit]
            exact hk_norm rv' m' inPos' outPos' bits' hold' strmVals' stateVals' true
              hm' hmut' hin_le6 hout_lt257
      · rw [show Sem.cmpOrd .ge (↑ctx.availOut0) (↑(275 : Nat)) = false from by
          simp [Sem.cmpOrd]; omega]
        simp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
        refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
        refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
        exact hk_norm rv ctx.mInit ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0
          init.strmVals init.stateVals false hm0 (MemMutRange.refl _ _ _ _) hin_le6_init hout_lt257_init
    · rw [show Sem.cmpOrd .ge (↑ctx.availIn0) (↑(16 : Nat)) = false from by
        simp [Sem.cmpOrd]; omega]
      simp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      exact hk_norm rv ctx.mInit ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat ctx.bits0 ctx.hold0
        init.strmVals init.stateVals false hm0 (MemMutRange.refl _ _ _ _) hin_le6_init hout_lt257_init

end Zlib.Proof

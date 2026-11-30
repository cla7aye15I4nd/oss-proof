import Zlib.Proof.Inffast.LoopFBHead

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

theorem inffast_dolen_fb_op16_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_len : ContPost} {s0 : SymState}
    (b : LoopFBBase prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos0_it inPos outPos bits hold idx opv bitsv valv : Nat} {hereOff : Int64}
    {strmVals stateVals : FieldVals}
    (hm : InffastMut b.ctx rv m b.ctx.osInit inPos outPos bits hold 16200 strmVals stateVals true false)
    (hent : LoopEntryOK b m inPos outPos bits true true)
    (hin0_le6 : inPos0_it ≤ b.ctx.inCap - 6)
    (hout_lt257 : outPos < b.ctx.outCap - 257)
    (hin_ge_it : inPos0_it ≤ inPos) (hin_le_it : inPos ≤ inPos0_it + 2)
    (hpot : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits : Int) ≤ 15)
    (_hidx_lt : idx < b.ctx.lcnt)
    (_hhereOff : hereOff.toInt = b.ctx.lcOff.toInt + (idx * 4 : Nat))
    (hopv_lt : opv < 256) (hvalv_lt : valv < 65536)
    (hextra_le : opv &&& 15 ≤ 5) (hval_ge3 : 3 ≤ valv)
    (hval_bound : valv + (2 ^ (opv &&& 15) - 1) ≤ 258)
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hrv_here : rv.here = .ptr b.ctx.lcBid hereOff)
    (hst_here : StructAt prog.tags m b.ctx.lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' outPos' bits' hold' : Nat),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m' inPos' outPos' bits' true true →
      inPos ≤ inPos' → inPos' ≤ inPos0_it + 6 →
      outPos ≤ outPos' → outPos' ≤ outPos + 258 →
      8 * (b.ctx.inCap - inPos') + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_len.normal { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' bits' hold' : Nat)
      (strmVals' stateVals' : FieldVals) (isLive : Bool),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos bits' hold' 16209
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos bits' true isLive →
      k_len.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_goto_dist : ∀ (rv' : InffastRegs) (inPos' bits' hold' len' idx' : Nat) (hereOff' : Int64),
      InffastMut b.ctx rv' m b.ctx.osInit inPos' outPos bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m inPos' outPos bits' true true →
      inPos ≤ inPos' → inPos' ≤ inPos0_it + 5 →
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits' →
      8 * ((inPos' - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) →
      idx' < b.ctx.dcnt →
      hereOff'.toInt = b.ctx.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      8 * (b.ctx.inCap - inPos') + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_len.onGoto "dodist" { regs := rv'.toEnv, stack := [], mem := m, os := b.ctx.osInit }) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_len { regs := rv.toEnv, stack := [], mem := m, os := b.ctx.osInit }
      (.block
        (AnnStmt.ofCStmtList
          [ .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
            .expr (.assign .andEq (.var "op") (.lit 15 .i32 .none .dec none)),
            .ifStmt (.var "op")
              (.block [
                inffastRefillFB1Stmt,
                .expr (.assign .addEq (.var "len")
                  (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
                    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))),
                .expr (.assign .shrEq (.var "hold") (.var "op")),
                .expr (.assign .subEq (.var "bits") (.var "op")) ])
              none,
            inffastRefillFB2Stmt,
            .expr (.assign .eq (.var "here")
              (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold") (.var "dmask"))))),
            .labelStmt "dodist" .nop ] ++
          inffastDodistFBBlockAnn)) := by
  have htags : prog.tags = (progOfTUs Zlib.allFiles).tags := b.hprog ▸ b.ctx.htags
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
  have hhold_lt : hold < 2 ^ 64 := hm.hhold_bound
  have hmut_ob0 : MemMutRange b.ctx.mInit m b.ctx.ob b.ctx.outOff0.toInt.toNat b.ctx.outCap :=
    b.hmut_ob0.trans (hent.memMut_ob.widen b.hm0.hout_bounds.1 (Nat.le_refl _))
  have hdc_ptr : CodeTableValid prog.tags m (.ptr b.ctx.dcBid b.ctx.dcOff) b.ctx.distbits b.ctx.dcnt true := by
    have hdc0 : CodeTableValid prog.tags b.ctx.mInit b.ctx.dcodeVal b.ctx.distbits b.ctx.dcnt true := by
      have h0 := b.ctx.hdc; rwa [b.hprog] at h0
    rw [b.ctx.hdcodeVal] at hdc0
    exact codeTableValid_of_memMut_ne hdc0 rfl b.ctx.hdc_ne_ob hmut_ob0
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.map, List.cons_append, List.nil_append]
  rw [vcStmtGen_block_cons_mk]
  -- `[0]` `len = (unsigned)(here->val);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
  rw [InffastRegs.lookup_len]; vc_unfold_to_loop
  refine vcExprR_here_val (rv := rv) htags hrv_here hst_here ?_
  vc_unfold
  rw [InffastRegs.lookup_len]; vc_unfold
  have hvalv_u32 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u16.bits valv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits valv := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu16_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hvalv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_len]
  -- `[1]` `op &= 15;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [hrv_op]; vc_unfold
  have h15_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat = 15 := rfl
  have hband15 : (BitVec.ofNat IntKind.u32.bits opv &&&
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt) =
      BitVec.ofNat IntKind.u32.bits (opv &&& 15) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hopv_u32_nat, h15_u32, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega)]
  rw [hband15]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op]
  let op_e := opv &&& 15
  have hop_e_nat : (BitVec.ofNat IntKind.u32.bits op_e).toNat = op_e := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  -- Unified continuation after `[2]` `if (op) { ... }`
  let afterLenExtra :
      ∀ (inPos1 bits1 hold1 lenv : Nat),
        inPos ≤ inPos1 → inPos1 ≤ inPos0_it + 3 →
        bits1 < 32 → hold1 < 2 ^ 64 →
        3 ≤ lenv → lenv ≤ 258 →
        8 * ((inPos1 - inPos0_it : Nat) : Int) - (bits1 : Int) ≤ 20 →
        8 * (inPos1 : Int) - (bits1 : Int) ≥
          8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 →
        8 * (inPos1 : Int) - (bits1 : Int) ≥
          8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 →
        8 * (b.ctx.inCap - inPos1) + bits1 ≤ 8 * (b.ctx.inCap - inPos) + bits →
        vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
          retTy
          { k_len with
            normal := fun s' => k_len.normal (s'.exitBlock rv.toEnv.length 0)
            onBreak := fun s' => k_len.onBreak (s'.exitBlock rv.toEnv.length 0)
            onContinue := fun s' => k_len.onContinue (s'.exitBlock rv.toEnv.length 0)
            onGoto := fun lbl s' => k_len.onGoto lbl (s'.exitBlock rv.toEnv.length 0) }
          { regs := { { { { { rv with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
              with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_e) }
              with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos1) }
              with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold1) }
              with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits1) }.toEnv,
            stack := [], mem := m, os := b.ctx.osInit }
          (AnnStmt.ofCStmtList
            [ inffastRefillFB2Stmt,
              .expr (.assign .eq (.var "here")
                (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold") (.var "dmask"))))),
              .labelStmt "dodist" .nop ] ++
            inffastDodistFBBlockAnn) := by
    intro inPos1 bits1 hold1 lenv hin1_ge hin1_le hb1_lt32 hhold1_lt hlen_ge hlen_le
      hpot1 hcons1 hcons1_e hmeas1
    have h_inCap6 : 6 ≤ b.ctx.inCap := by
      have := b.ctx.hin0; have := b.ctx.hinCap; omega
    dsimp only [AnnStmt.ofCStmtList, List.cons_append, List.nil_append]
    -- `[3]` `inffastRefillFB2Stmt`
    refine inffast_refill_fb2_vc hm.hin_buf (by have := hm.hin_bounds.1; omega)
      (by omega) (fun _ => by omega) rfl rfl rfl ?_
    intro hold2_bv
    let inPos2 := if bits1 < 15 then inPos1 + 2 else inPos1
    let bits2 := if bits1 < 15 then bits1 + 16 else bits1
    let hold2 := hold2_bv.toNat
    have hhold2_lt : hold2 < 2 ^ 64 := BitVec.isLt _
    have hhold2_bv : hold2_bv = BitVec.ofNat IntKind.u64.bits hold2 := by
      apply BitVec.eq_of_toNat_eq
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold2_lt]; rfl
    rw [hhold2_bv]
    have hin2_ge : inPos ≤ inPos2 := by dsimp [inPos2]; split <;> omega
    have hin2_le : inPos2 ≤ inPos0_it + 5 := by dsimp [inPos2]; split <;> omega
    have hb2_ge15 : 15 ≤ bits2 := by dsimp [bits2]; split <;> omega
    have hb2_lt32 : bits2 < 32 := by dsimp [bits2]; split <;> omega
    have hpot2 : 8 * ((inPos2 - inPos0_it : Nat) : Int) - (bits2 : Int) ≤ 20 := by
      dsimp [inPos2, bits2]; split <;> omega
    have hcons2 : 8 * (inPos2 : Int) - (bits2 : Int) ≥
        8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
      dsimp [inPos2, bits2]; split <;> omega
    have hcons2_e : 8 * (inPos2 : Int) - (bits2 : Int) ≥
        8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
      dsimp [inPos2, bits2]; split <;> omega
    have hmeas2 : 8 * (b.ctx.inCap - inPos2) + bits2 ≤ 8 * (b.ctx.inCap - inPos) + bits := by
      dsimp [inPos2, bits2]; split <;> omega
    -- `[4]` `here = dcode + (hold & dmask);`
    dsimp only
    rw [show ((AnnStmt.ofCStmtListWithStack []
        [ CStmt.expr (.assign .eq (.var "here")
            (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold") (.var "dmask"))))),
          CStmt.labelStmt "dodist" .nop ]).append inffastDodistFBBlockAnn) =
        (.expr (.assign .eq (.var "here")
          (.binary .add (.var "dcode") (.paren (.binary .bitAnd (.var "hold") (.var "dmask"))))) ::
          .labelStmt "dodist" .nop :: inffastDodistFBBlockAnn) from rfl]
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_here]; vc_unfold
    rw [InffastRegs.lookup_dcode, hm.hrv_dcode, b.ctx.hdcodeVal]; vc_unfold
    rw [InffastRegs.lookup_hold]; vc_unfold
    have hdmask_u32 : b.ctx.distmask =
        BitVec.ofNat IntKind.u32.bits (2 ^ b.ctx.distbits - 1) := b.ctx.hdmask
    rw [InffastRegs.lookup_dmask, hm.hrv_dmask, hdmask_u32]; vc_unfold
    let dmBv := BitVec.ofNat IntKind.u64.bits hold2 &&&
      BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits (2 ^ b.ctx.distbits - 1)).toNat : Int)
    have hdm_nat : dmBv.toNat = hold2 % 2 ^ b.ctx.distbits :=
      bv_u64_bitAnd_u32_mask_eq b.ctx.hdbits.2.1
    have hdm_lt_root : dmBv.toNat < 2 ^ b.ctx.distbits := by
      rw [hdm_nat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let idx_d := dmBv.toNat
    have hidx_d_lt : idx_d < b.ctx.dcnt := by have := b.ctx.hdbits.2.2; omega
    let dHereOff := Int64.ofInt (b.ctx.dcOff.toInt + (idx_d * 4 : Nat))
    have hadd_d : Sem.applyBinary zlibPointerConfig prog.tags m .add
        (.ptr b.ctx.dcBid b.ctx.dcOff) codeConstPtrTy (.int .u64 dmBv) (.int .u64) =
        some (.ptr b.ctx.dcBid dHereOff, codeConstPtrTy.unqual) := by
      refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
      exact evalPtrAdd_codeTable hdc_ptr (by omega) rfl
    rw [hadd_d]; vc_unfold
    rw [InffastRegs.lookup_here]; vc_unfold
    refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_here]
    -- `[5]` `.labelStmt "dodist" .nop`
    dsimp only
    rw [vcStmtListGen_cons_nonempty
          (by dsimp [AnnStmt.ofCStmtWithStack, inffastDodistFBBlockAnn]; exact List.cons_ne_nil _ _),
      vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk]
    dsimp only
    rw [← b.ctx.hdcodeVal, ← hm.hrv_dcode, ← hdmask_u32, ← hm.hrv_dmask]
    let rv_d : InffastRegs :=
      { { { { { { rv with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
          with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_e) }
          with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
          with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold2) }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits2) }
          with here := .ptr b.ctx.dcBid dHereOff }
    have hm_d : InffastMut b.ctx rv_d m b.ctx.osInit inPos2 outPos bits2 hold2 16200
        strmVals stateVals true false :=
      { hm with
        hin_bounds := ⟨by have := hm.hin_bounds.1; omega, by omega⟩
        hbits_bound := by simpa using hb2_lt32
        hhold_bound := hhold2_lt
        hconserve := hcons2
        hrv_in := rfl
        hrv_hold := fun _ => rfl
        hrv_hold8 := fun h => by cases h
        hrv_bits := rfl }
    have hdHereOff_toInt : dHereOff.toInt = b.ctx.dcOff.toInt + (idx_d * 4 : Nat) := by
      rcases hdc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
      have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
      have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
      exact int64_ofInt_toInt (by omega) (by omega)
    have hbits_d_root : (if idx_d < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits2 := by
      dsimp only [idx_d]; simp only [hdm_lt_root, ↓reduceIte]; omega
    have hpot_d : 8 * ((inPos2 - inPos0_it : Nat) : Int) - (bits2 : Int) ≤
        (if idx_d < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) := by
      dsimp only [idx_d]; simp only [hdm_lt_root, ↓reduceIte]; omega
    have hent_d : LoopEntryOK b m inPos2 outPos bits2 true true :=
      hent.with_in_bits hin2_ge (by simp only [↓reduceIte]; omega)
    refine inffast_dodist_fb_vc h userExt b (rv := rv_d) hm_d hent_d hin0_le6 hout_lt257
      (by omega) hin2_le hlen_ge hlen_le hbits_d_root hpot_d hidx_d_lt hdHereOff_toInt
      rfl rfl ?_ ?_ ?_
    · intro m' rv' inPos' outPos' bits' hold' hm' hent' hin'_ge hin'_le hout'_ge hout'_le hmeas'
      dsimp only
      rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_norm m' rv' inPos' outPos' bits' hold' hm' hent' (by omega) (by omega) hout'_ge (by omega) (by omega)
    · intro m' rv' inPos' bits' hold' strmVals' stateVals' isLive hm' hent'
      dsimp only
      rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_brk m' rv' inPos' bits' hold' strmVals' stateVals' isLive hm' hent'
    · intro rv' bits' hold' idx' hereOff' hm' hent' hbits'_root hpot' hidx'_lt hhereOff'_toInt
        hrv'_here hrv'_len hmeas'
      dsimp only
      rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_goto_dist rv' inPos2 bits' hold' lenv idx' hereOff' hm' hent' hin2_ge hin2_le
        hlen_ge hlen_le hbits'_root hpot' hidx'_lt hhereOff'_toInt hrv'_here hrv'_len (by omega)
  -- `[2]` `if (op) { ... }`
  rw [InffastRegs.lookup_op]; vc_unfold
  by_cases hop_nz : op_e ≠ 0
  · have hhop_bv_ne : BitVec.ofNat IntKind.u32.bits op_e ≠ 0 := by
      intro heq; apply hop_nz
      have h := congrArg BitVec.toNat heq
      rw [hop_e_nat] at h; exact h
    refine ⟨fun _ => ?_, fun hbad => False.elim (hbad hhop_bv_ne)⟩
    rw [vcStmtGen_block_cons_mk]
    -- `[2.0]` `inffastRefillFB1Stmt`
    have h_inCap6 : 6 ≤ b.ctx.inCap := by
      have := b.ctx.hin0; have := b.ctx.hinCap; omega
    refine inffast_refill_fb1_vc hm.hin_buf hm.hin_bounds.1 (by omega) (by omega)
      (fun _ => ⟨by omega, by omega⟩) hm.hrv_in (hm.hrv_hold rfl) hm.hrv_bits rfl ?_
    intro hold1_bv
    let inPos1 := if bits < op_e then inPos + 1 else inPos
    let bits1 := if bits < op_e then bits + 8 else bits
    let hold1 := hold1_bv.toNat
    have hhold1_lt : hold1 < 2 ^ 64 := BitVec.isLt _
    have hhold1_bv : hold1_bv = BitVec.ofNat IntKind.u64.bits hold1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold1_lt]; rfl
    rw [hhold1_bv]
    have hin1_ge : inPos ≤ inPos1 := by dsimp [inPos1]; split <;> omega
    have hin1_le : inPos1 ≤ inPos0_it + 3 := by dsimp [inPos1]; split <;> omega
    have hop_le_b1 : op_e ≤ bits1 := by dsimp [bits1]; split <;> omega
    have hb1_lt32 : bits1 < 32 := by dsimp [bits1]; split <;> omega
    have hpot1_pre : 8 * ((inPos1 - inPos0_it : Nat) : Int) - (bits1 : Int) ≤ 15 := by
      dsimp [inPos1, bits1]; split <;> omega
    -- `[2.1]` `len += (unsigned)hold & ((1U << op) - 1);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_len]; vc_unfold
    rw [InffastRegs.lookup_hold]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    rw [hop_e_nat]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    vc_unfold; simp only [Int.toNat_natCast]
    have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
    have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< op_e) =
        BitVec.ofNat IntKind.u32.bits (1 <<< op_e) := by
      apply BitVec.eq_of_toNat_eq
      have h1lt : 1 <<< op_e < 2 ^ 32 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : op_e ≤ 15)) (by decide)
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
        show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
    rw [h1shl, hshl_eq]
    let extra := hold1 % 2 ^ op_e
    have hextra_nat : (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold1).toNat : Int) &&&
        (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)).toNat = extra :=
      bv_u32_cast_u64_bitAnd_shl1_sub1_eq (hold8 := hold1) (k := op_e) (by omega)
    have hextra_lt : extra < 2 ^ op_e := Nat.mod_lt _ (Nat.pow_pos (by decide))
    let lenv := valv + extra
    have hlenv_ge : 3 ≤ lenv := by omega
    have hlenv_le : lenv ≤ 258 := by dsimp only [lenv, op_e] at *; omega
    have hlen_add : BitVec.ofNat IntKind.u32.bits valv +
        (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold1).toNat : Int) &&&
          (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)) =
        BitVec.ofNat IntKind.u32.bits lenv := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hextra_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
        Nat.mod_eq_of_lt (by omega : valv < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : lenv < 2 ^ 32)]
    rw [InffastRegs.lookup_len]; vc_unfold
    rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hlen_add]; vc_unfold
    refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_len]
    -- `[2.2]` `hold >>= op;`
    rw [InffastRegs.lookup_hold]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    rw [InffastRegs.lookup_hold]; vc_unfold
    rw [hop_e_nat]; simp only [Int.toNat_natCast]
    let hold2 := (BitVec.ofNat IntKind.u64.bits hold1 >>> op_e).toNat
    have hhold2_lt : hold2 < 2 ^ 64 := BitVec.isLt _
    have hhold2_bv : (BitVec.ofNat IntKind.u64.bits hold1 >>> op_e) =
        BitVec.ofNat IntKind.u64.bits hold2 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold2_lt]; rfl
    rw [hhold2_bv]
    refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_hold]
    -- `[2.3]` `bits -= op;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_bits]; vc_unfold
    rw [InffastRegs.lookup_op]; vc_unfold
    rw [InffastRegs.lookup_bits]; vc_unfold
    let bits2 := bits1 - op_e
    have hbits2_lt32 : bits2 < 32 := by omega
    have hbits2_sub : BitVec.ofNat IntKind.u32.bits bits1 - BitVec.ofNat IntKind.u32.bits op_e =
        BitVec.ofNat IntKind.u32.bits bits2 := by
      have hrhs : (BitVec.ofNat IntKind.u32.bits bits2).toNat = bits2 := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      have hb1_nat : (BitVec.ofNat IntKind.u32.bits bits1).toNat = bits1 := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hb1_nat, hop_e_nat, hrhs, hu32_bits,
        show 2 ^ 32 - op_e + bits1 = 2 ^ 32 + bits2 by dsimp [bits2]; omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hbits2_sub]
    refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
    rw [InffastRegs.set_bits]
    dsimp only
    simp only [InffastRegs.length_toEnv]
    rw [exitBlock_inffastRegs _ 27 0 rfl rfl]
    have hpot2 : 8 * ((inPos1 - inPos0_it : Nat) : Int) - (bits2 : Int) ≤ 20 := by omega
    have hcons2 : 8 * (inPos1 : Int) - (bits2 : Int) ≥
        8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
      have := hm.hconserve; simp only [↓reduceIte] at this
      dsimp [inPos1, bits2, bits1] at *; split <;> omega
    have hcons2_e : 8 * (inPos1 : Int) - (bits2 : Int) ≥
        8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
      have := hent.hconserve; simp only [↓reduceIte] at this
      dsimp [inPos1, bits2, bits1] at *; split <;> omega
    have hmeas2 : 8 * (b.ctx.inCap - inPos1) + bits2 ≤ 8 * (b.ctx.inCap - inPos) + bits := by
      dsimp [inPos1, bits2, bits1]; split <;> omega
    exact afterLenExtra inPos1 bits2 hold2 lenv hin1_ge hin1_le hbits2_lt32 hhold2_lt
      hlenv_ge hlenv_le hpot2 hcons2 hcons2_e hmeas2
  · have hop_z : op_e = 0 := Classical.not_not.mp hop_nz
    have hop_bv_z : BitVec.ofNat IntKind.u32.bits op_e = 0 := by rw [hop_z]; rfl
    rw [hop_bv_z]
    refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
    rw [hm.hrv_in, hm.hrv_hold rfl, hm.hrv_bits]
    have hcons1 : 8 * (inPos : Int) - (bits : Int) ≥
        8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
      have := hm.hconserve; simp only [↓reduceIte] at this; exact this
    have hcons1_e : 8 * (inPos : Int) - (bits : Int) ≥
        8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
      have := hent.hconserve; simp only [↓reduceIte] at this; exact this
    have ha := afterLenExtra inPos bits hold valv (Nat.le_refl _) (by omega) hbits_lt32 hhold_lt
      hval_ge3 (by omega) (by omega) hcons1 hcons1_e (Nat.le_refl _)
    rwa [hop_bv_z] at ha

theorem inffast_dolen_fb_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_len : ContPost} {s0 : SymState}
    (b : LoopFBBase prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos0_it inPos outPos bits hold idx : Nat} {hereOff : Int64}
    {strmVals stateVals : FieldVals} {madeProg madeProgLoop : Bool}
    (hm : InffastMut b.ctx rv m b.ctx.osInit inPos outPos bits hold 16200 strmVals stateVals madeProg false)
    (hent : LoopEntryOK b m inPos outPos bits madeProgLoop true)
    (hin0_le6 : inPos0_it ≤ b.ctx.inCap - 6)
    (hout_lt257 : outPos < b.ctx.outCap - 257)
    (hin_ge_it : inPos0_it ≤ inPos) (hin_le_it : inPos ≤ inPos0_it + 2)
    (hbits_ge : (if idx < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits)
    (hpot : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits : Int) ≤
      (if idx < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)))
    (hidx_lt : idx < b.ctx.lcnt)
    (hhereOff : hereOff.toInt = b.ctx.lcOff.toInt + (idx * 4 : Nat))
    (hrv_here : rv.here = .ptr b.ctx.lcBid hereOff)
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' outPos' bits' hold' : Nat),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m' inPos' outPos' bits' true true →
      inPos ≤ inPos' → inPos' ≤ inPos0_it + 6 →
      outPos ≤ outPos' → outPos' ≤ outPos + 258 →
      8 * (b.ctx.inCap - inPos') + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_len.normal { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' bits' hold' mode' : Nat)
      (strmVals' stateVals' : FieldVals) (isLive : Bool),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos bits' hold' mode'
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos bits' true isLive →
      (mode' = 16191 ∨ mode' = 16209) →
      k_len.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_goto_len : ∀ (rv' : InffastRegs) (bits' hold' idx' : Nat) (hereOff' : Int64),
      InffastMut b.ctx rv' m b.ctx.osInit inPos outPos bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m inPos outPos bits' true true →
      (if idx' < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits' →
      8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)) →
      idx' < b.ctx.lcnt →
      hereOff'.toInt = b.ctx.lcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.lcBid hereOff' →
      8 * (b.ctx.inCap - inPos) + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_len.onGoto "dolen" { regs := rv'.toEnv, stack := [], mem := m, os := b.ctx.osInit })
    (hk_goto_dist : ∀ (rv' : InffastRegs) (inPos' bits' hold' len' idx' : Nat) (hereOff' : Int64),
      InffastMut b.ctx rv' m b.ctx.osInit inPos' outPos bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m inPos' outPos bits' true true →
      inPos ≤ inPos' → inPos' ≤ inPos0_it + 5 →
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits' →
      8 * ((inPos' - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) →
      idx' < b.ctx.dcnt →
      hereOff'.toInt = b.ctx.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      8 * (b.ctx.inCap - inPos') + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_len.onGoto "dodist" { regs := rv'.toEnv, stack := [], mem := m, os := b.ctx.osInit }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_len { regs := rv.toEnv, stack := [], mem := m, os := b.ctx.osInit }
      inffastDolenFBTailAnn := by
  have htags : prog.tags = (progOfTUs Zlib.allFiles).tags := b.hprog ▸ b.ctx.htags
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
  have hhold_lt : hold < 2 ^ 64 := hm.hhold_bound
  have hcb : CursorBuf m b.ctx.ob b.ctx.begPos outPos b.ctx.outCap := hm.hout_buf
  have hmut_ob_e : MemMutRange b.mEntry m b.ctx.ob b.outPos0 b.ctx.outCap := hent.memMut_ob
  have hmut_ob0 : MemMutRange b.ctx.mInit m b.ctx.ob b.ctx.outOff0.toInt.toNat b.ctx.outCap :=
    b.hmut_ob0.trans (hmut_ob_e.widen b.hm0.hout_bounds.1 (Nat.le_refl _))
  have hlc_ptr : CodeTableValid prog.tags m (.ptr b.ctx.lcBid b.ctx.lcOff) b.ctx.lenbits b.ctx.lcnt false := by
    have hlc0 : CodeTableValid prog.tags b.ctx.mInit b.ctx.lcodeVal b.ctx.lenbits b.ctx.lcnt false := by
      have h0 := b.ctx.hlc; rwa [b.hprog] at h0
    rw [b.ctx.hlcodeVal] at hlc0
    exact codeTableValid_of_memMut_ne hlc0 rfl b.ctx.hlc_ne_ob hmut_ob0
  obtain ⟨opv, bitsv, valv, hopv_lt, hbitsv_lt, hvalv_lt, hslot, hst_here⟩ :=
    hlc_ptr.elemStructAt htags hidx_lt
  have hhere_eq : hereOff = Int64.ofInt (b.ctx.lcOff.toInt + (idx * 4 : Nat)) :=
    hereOff_eq_of_toInt hlc_ptr hidx_lt hhereOff
  have hst_here' : StructAt prog.tags m b.ctx.lcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))) :=
    hhere_eq ▸ hst_here
  obtain ⟨hbitsv_ge, hbitsv_le, hbitsv_root, hslot_cases⟩ := codeSlotEntry_len_props hslot
  have hlb_le : b.ctx.lenbits ≤ 15 := b.ctx.hlbits.2.1
  have hbits_sub_ok : bitsv ≤ bits := by
    by_cases hr : idx < 2 ^ b.ctx.lenbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  dsimp only [inffastDolenFBTailAnn, List.take, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map, List.cons_append, List.nil_append]
  refine inffast_consume_here_bits_fb_vc htags hbitsv_ge hbitsv_le hbits_sub_ok (by omega)
    hopv_lt hvalv_lt hrv_here (hm.hrv_hold rfl) hm.hrv_bits hst_here' ?_
  intro hold' bits' hhold'_lt hbits'_eq
  have hbits'_lt32 : bits' < 32 := by omega
  have hpot' : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤ 15 := by
    by_cases hr : idx < 2 ^ b.ctx.lenbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hpot; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hpot; omega
  have hconserve_c : 8 * (inPos : Int) - (bits' : Int) ≥
      8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
    have := hm.hconserve
    by_cases hmprog : madeProg = true
    · simp only [hmprog, ↓reduceIte] at this; omega
    · simp only [hmprog, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hconserve_ce : 8 * (inPos : Int) - (bits' : Int) ≥
      8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
    have := hent.hconserve
    by_cases hmprog : madeProgLoop = true
    · simp only [hmprog, ↓reduceIte] at this; omega
    · simp only [hmprog, Bool.false_eq_true, ↓reduceIte] at this; omega
  let rv_c : InffastRegs :=
    { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
        with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold') }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
  have hm_c : InffastMut b.ctx rv_c m b.ctx.osInit inPos outPos bits' hold' 16200
      strmVals stateVals true false :=
    { hm with
      hbits_bound := by simpa using hbits'_lt32
      hhold_bound := hhold'_lt
      hconserve := hconserve_c
      hrv_hold := fun _ => rfl
      hrv_hold8 := fun h => by cases h
      hrv_bits := rfl }
  have hent_c : LoopEntryOK b m inPos outPos bits' true true :=
    hent.with_in_bits (Nat.le_refl _) (by simpa using hconserve_ce)
  -- `[4]` `if (op == 0) ...`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have h16_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat = 16 := rfl
  have h32_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 32).toInt).toNat = 32 := rfl
  have h64_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat = 64 := rfl
  have hob0_some : (b.ctx.mInit.blocks b.ctx.ob).isSome = true := by
    rcases b.ctx.hout0_buf with ⟨blk, hb, _⟩; simp [hb]
  rcases hslot_cases with
      ⟨hop0, _hval_le⟩ |
      ⟨hop_ne, h16_ne, hextra_le, _, hval_ge3, hval_bound⟩ |
      ⟨hop_ne, h16_eq, h64_eq, hisRoot, hopv_ge1, hbitsv_eq_root, hop_plus_root, h2r_le_val, hsub_cnt⟩ |
      ⟨hop_ne, h16_eq, h64_ne⟩
  · -- Case 1: `op == 0` -> write literal
    have hop_eq_t :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = true := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, hop0]; rfl
    constructor
    · intro _
      rw [vcStmtGen_block_cons_mk]
      have hout_fit : outPos + 1 ≤ b.ctx.outCap := by omega
      refine inffast_write_lit_vc (rv := rv_c) htags hcb (by omega) hout_fit hvalv_lt
        hm.hrv_out hrv_here (hhere_eq ▸ hst_here) ?_
      intro m' hcb' hmut'
      let rv' : InffastRegs := { rv_c with outPtr := .ptr b.ctx.ob (Int64.ofNat (outPos + 1)) }
      have hm' := hm_c.step_fb hmut' hcb' (Nat.le_refl _) (by have := hm.hin_bounds.2; omega)
        (Nat.le_add_right _ _) (by omega) hbits'_lt32 hhold'_lt (madeProg' := true) hconserve_c
        hm.hrv_strm hm.hrv_start hm.hrv_state hm.hrv_in hm.hrv_last rfl hm.hrv_beg hm.hrv_end
        hm.hrv_wsize hm.hrv_whave hm.hrv_wnext hm.hrv_window hm.hrv_back rfl rfl
        hm.hrv_lcode hm.hrv_dcode hm.hrv_lmask hm.hrv_dmask (rv' := rv')
      have hent' : LoopEntryOK b m' inPos (outPos + 1) bits' true true :=
        hent_c.step_memMut hm_c hmut' (Nat.le_refl _) (Nat.le_add_right _ _) (by omega)
          (by simpa using hconserve_ce)
      rw [vcStmtListGen_nil_mk]; dsimp only
      rw [List.length_nil, show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_norm m' rv' inPos (outPos + 1) bits' hold' hm' hent' (Nat.le_refl _) (by omega)
        (Nat.le_add_right _ _) (by omega) (by omega)
    · intro h0; exfalso; rw [hop_eq_t] at h0; exact h0 (by decide)
  · -- Case 2: `op != 0 ∧ op & 16 != 0`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro _
        refine inffast_dolen_fb_op16_vc h userExt b (rv := rv_c) hm_c hent_c hin0_le6 hout_lt257
          hin_ge_it hin_le_it hpot' hidx_lt hhereOff hopv_lt hvalv_lt hextra_le hval_ge3
          (by rw [Nat.shiftLeft_eq, Nat.one_mul] at hval_bound; exact hval_bound) rfl hrv_here
          hst_here'
          (fun m' rv' inPos' outPos' bits'_1 hold' hm' hent' h1 h2 h3 h4 hlt =>
            hk_norm m' rv' inPos' outPos' bits'_1 hold' hm' hent' h1 h2 h3 h4 (by omega))
          (fun m' rv' inPos' bits' hold' strmVals' stateVals' isLive hm' hent' =>
            hk_brk m' rv' inPos' bits' hold' 16209 strmVals' stateVals' isLive hm' hent' (Or.inr rfl))
          (fun rv' inPos' bits'_1 hold' len' idx' hereOff' hm' hent' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hlt =>
            hk_goto_dist rv' inPos' bits'_1 hold' len' idx' hereOff' hm' hent' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by omega))
      · intro h0; exfalso; apply h0; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, hopv_u32_nat] at this; exact h16_ne this
  · -- Case 3: `op != 0 ∧ op & 16 == 0 ∧ op & 64 == 0` -> subtable `goto dolen`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
      · intro _
        rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hband64_nat :
            ((BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) = 0 := by
          rw [BitVec.toNat_and, hopv_u32_nat, h64_u32, h64_eq]; rfl
        constructor
        · intro _; rw [vcStmtGen_block_cons_mk]
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
          rw [InffastRegs.lookup_here]; vc_unfold_to_loop
          rw [InffastRegs.lookup_lcode, hm.hrv_lcode, b.ctx.hlcodeVal]; vc_unfold_to_loop
          refine vcExprR_here_val (rv := { rv_c with lcode := .ptr b.ctx.lcBid b.ctx.lcOff })
            htags hrv_here hst_here' ?_
          vc_unfold
          have hadd1 : Sem.applyBinary zlibPointerConfig prog.tags m .add
              (.ptr b.ctx.lcBid b.ctx.lcOff) codeConstPtrTy
              (.int .u16 (BitVec.ofNat IntKind.u16.bits valv)) (.int .u16) =
              some (.ptr b.ctx.lcBid (Int64.ofInt (b.ctx.lcOff.toInt + (valv * 4 : Nat))),
                codeConstPtrTy.unqual) := by
            refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
            have hvn : (BitVec.ofNat IntKind.u16.bits valv).toNat = valv := by
              rw [BitVec.toNat_ofNat, hu16_bits, Nat.mod_eq_of_lt (by omega)]
            rw [hvn]
            have hvalv_le_lcnt : valv ≤ b.ctx.lcnt := by
              rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt
              have := Nat.one_le_pow opv 2 (by decide); omega
            exact evalPtrAdd_codeTable hlc_ptr hvalv_le_lcnt rfl
          rw [hadd1]; vc_unfold
          rw [InffastRegs.lookup_hold]; vc_unfold
          rw [InffastRegs.lookup_op]; vc_unfold
          dsimp only [rv_c]; vc_unfold
          rw [hopv_u32_nat]
          have hopv_le14 : opv ≤ 14 := by have := b.ctx.hlbits.1; omega
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          vc_unfold; simp only [Int.toNat_natCast]
          have h1shl : BitVec.ofInt IntKind.u32.bits 1 = BitVec.ofNat IntKind.u32.bits 1 := rfl
          have hshl_eq : (BitVec.ofNat IntKind.u32.bits 1 <<< opv) =
              BitVec.ofNat IntKind.u32.bits (1 <<< opv) := by
            apply BitVec.eq_of_toNat_eq
            have h1lt : 1 <<< opv < 2 ^ 32 := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]
              exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : opv ≤ 15)) (by decide)
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
              show (1 % 2 ^ 32) = 1 from rfl, Nat.mod_eq_of_lt h1lt]
          rw [h1shl, hshl_eq]
          let extraBv := BitVec.ofNat IntKind.u64.bits hold' &&&
            BitVec.ofInt IntKind.u64.bits
              ((BitVec.ofNat IntKind.u32.bits (1 <<< opv) - BitVec.ofInt IntKind.u32.bits 1).toNat : Int)
          have hextra_nat : extraBv.toNat = hold' % 2 ^ opv :=
            bv_u64_bitAnd_shl1_sub1_eq (hold8 := hold') (k := opv) (by omega)
          have hextra_lt : extraBv.toNat < 2 ^ opv := by
            rw [hextra_nat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
          let idx' := valv + extraBv.toNat
          have hidx'_ge : 2 ^ b.ctx.lenbits ≤ idx' := by omega
          have hidx'_lt : idx' < b.ctx.lcnt := by
            rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt; omega
          let hereOff' := Int64.ofInt (b.ctx.lcOff.toInt + (idx' * 4 : Nat))
          have hadd2 : Sem.applyBinary zlibPointerConfig prog.tags m .add
              (.ptr b.ctx.lcBid (Int64.ofInt (b.ctx.lcOff.toInt + (valv * 4 : Nat))))
              codeConstPtrTy (.int .u64 extraBv) (.int .u64) =
              some (.ptr b.ctx.lcBid hereOff', codeConstPtrTy.unqual) := by
            refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
            have h1 := evalPtrAdd_codeTable_add hlc_ptr (el := .const_ codeCTy) (i := valv) (j := extraBv.toNat) (by omega) rfl
            dsimp only [hereOff', idx']; exact h1
          rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
          dsimp only [extraBv] at hadd2; rw [hadd2]; vc_unfold
          rw [InffastRegs.lookup_here]; vc_unfold
          refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
          rw [InffastRegs.set_here]
          rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
          let rv' : InffastRegs := { rv_c with here := .ptr b.ctx.lcBid hereOff' }
          have hhereOff'_toInt : hereOff'.toInt = b.ctx.lcOff.toInt + (idx' * 4 : Nat) := by
            rcases hlc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
            have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
            have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
            exact int64_ofInt_toInt (by omega) (by omega)
          have hisRoot_t : idx < 2 ^ b.ctx.lenbits := by
            rcases hlc_ptr with ⟨_, _, _, _, _, _, _, hptr, _, _, _, _⟩; cases hptr
            exact of_decide_eq_true (hisRoot ▸ rfl)
          have hbits'_root : (if idx' < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits' := by
            have hnot : ¬ (idx' < 2 ^ b.ctx.lenbits) := by omega
            simp only [hnot, ↓reduceIte]
            simp only [hisRoot_t, ↓reduceIte] at hbits_ge
            omega
          have hpot'' : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤
              (if idx' < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)) := by
            have hnot : ¬ (idx' < 2 ^ b.ctx.lenbits) := by omega
            simp only [hnot, ↓reduceIte]
            simp only [hisRoot_t, ↓reduceIte] at hpot
            omega
          dsimp only
          rw [← b.ctx.hlcodeVal, ← hm.hrv_lcode]
          rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
          exact hk_goto_len rv' bits' hold' idx' hereOff' { hm_c with } hent_c hbits'_root hpot''
            hidx'_lt hhereOff'_toInt rfl (by omega)
        · intro h0; exfalso; rw [hband64_nat] at h0; exact h0 (by decide)
  · -- Case 4: `op != 0 ∧ op & 16 == 0 ∧ op & 64 != 0` -> `TYPE` or `BAD`
    have hop_eq_f :
        (((BitVec.ofNat IntKind.u32.bits opv).toNat : Int) ==
          ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
      have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
      rw [h0_nat, hopv_u32_nat, beq_eq_false_iff_ne]; omega
    constructor
    · intro h0; exfalso; rw [hop_eq_f] at h0; exact h0 (by decide)
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
      · intro _
        rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hband64_pos :
            (BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat ≠ 0 := by
          rw [BitVec.toNat_and, hopv_u32_nat, h64_u32]; exact h64_ne
        have hband64_iff :
            (((BitVec.ofNat IntKind.u32.bits opv &&&
                BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) ==
              ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int)) = false := by
          have h0_nat : (BitVec.ofInt IntKind.u32.bits 0).toNat = 0 := rfl
          rw [h0_nat, beq_eq_false_iff_ne]; intro heq; apply hband64_pos; omega
        constructor
        · intro h0; exfalso; rw [hband64_iff] at h0; exact h0 (by decide)
        · intro _
          rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
          rw [InffastRegs.lookup_op]; vc_unfold
          by_cases h32 : opv &&& 32 ≠ 0
          · constructor
            · intro _
              rw [vcStmtGen_block_cons_mk]
              have hob_m_some : (m.blocks b.ctx.ob).isSome = true := by
                rcases hcb with ⟨blk, hb, _⟩; simp [hb]
              have hp_tags : b.ctx.prog.tags = prog.tags := congrArg Prog.tags b.hprog
              have hm_next_m : m.nextBlock ≤ m.nextBlock := Nat.le_refl _
              have hm_st_lt : b.ctx.stBid < m.nextBlock := hm.hstate.lt_nextBlock
              refine inffast_type_break_vc h (rv := rv_c) (m0 := m) (outOff0 := Int64.ofNat b.outPos0)
                hm_next_m b.ctx.hsb_st b.ctx.hob_sb.symm b.ctx.hob_st.symm hob_m_some
                (MemMutRange.refl _ _ _ _) hcb
                (by rw [← hp_tags]; exact hm.hstrm) hm.hstrm_state
                (by rw [← hp_tags]; exact hm.hstate) hm.hstate_sane
                hm.hrv_state ?_
              intro m' stateVals' hm_next' heff_m' hstrm' hstate' hstate_mode' hstate_sane' hcb' hpres'
              dsimp only
              rw [List.length_nil, show List.length _ = 27 from rfl,
                  exitBlock_inffastRegs rv_c 27 0 rfl rfl]
              have heff_e_c : LocalEffect b.mEntry m' b.ctx.osInit b.ctx.osInit
                  (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob (Int64.ofNat b.outPos0) b.ctx.outCap b.ctx.stBid)
                  (fun _ => False) (fun _ => False) (fun _ => False) :=
                localEffect_inffast_trans hent.heff heff_m'
              have heff' := b.liftEff heff_e_c
              have hob_eq_m : m'.blocks b.ctx.ob = m.blocks b.ctx.ob :=
                hpres' b.ctx.ob b.ctx.hob_st
              have hm' : InffastMut b.ctx rv_c m' b.ctx.osInit inPos outPos bits' hold' 16191
                  strmVals stateVals' true false :=
                { hm_next := Nat.le_trans hm.hm_next hm_next'
                  hos := rfl
                  heff := heff'
                  hob_same := fun h => hob_eq_m.trans (hm.hob_same h)
                  hin_bounds := hm.hin_bounds
                  hout_bounds := hm.hout_bounds
                  hbits_bound := by simpa using hbits'_lt32
                  hhold_bound := hhold'_lt
                  hconserve := hconserve_c
                  hmode := Or.inr (Or.inl rfl)
                  hmsg_ok := ⟨(fun hbad => nomatch hbad),
                    fun _ => (readField?_blocks_eq_same (hpres' b.ctx.sb b.ctx.hsb_st)).trans (hm.hmsg_ok.2 (by decide))⟩
                  hstrm := by rw [hp_tags]; exact hstrm'
                  hstrm_state := hm.hstrm_state
                  hstate := by rw [hp_tags]; exact hstate'
                  hstate_mode := hstate_mode'
                  hstate_sane := hstate_sane'
                  hin_buf := roByteBuf_of_localEffect_disjoint b.ctx.hin0_buf heff'
                    (not_touches_inffastMutRanges b.ctx.hib_sb b.ctx.hib_ob b.ctx.hib_st)
                  hout_buf := hcb'
                  hback_win := fun hbt hwh => ROByteBuf.blocks_eq (hm.hback_win hbt hwh) hob_eq_m
                  hwin_buf := fun hbf wb hwb hwh => by
                    refine roByteBuf_of_localEffect_disjoint (b.hm0.hwin_buf hbf wb hwb hwh) heff_e_c ?_
                    rcases b.ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb', hwb_st, hwb_ob, _, hwb_sb, _⟩
                    · omega
                    · rw [hwb] at hwb'; cases hwb'
                      exact not_touches_inffastMutRanges hwb_sb hwb_ob hwb_st
                  hrv_strm := hm.hrv_strm
                  hrv_start := hm.hrv_start
                  hrv_state := hm.hrv_state
                  hrv_in := hm.hrv_in
                  hrv_last := hm.hrv_last
                  hrv_out := hm.hrv_out
                  hrv_beg := hm.hrv_beg
                  hrv_end := hm.hrv_end
                  hrv_wsize := hm.hrv_wsize
                  hrv_whave := hm.hrv_whave
                  hrv_wnext := hm.hrv_wnext
                  hrv_window := hm.hrv_window
                  hrv_back := hm.hrv_back
                  hrv_hold := fun _ => rfl
                  hrv_hold8 := fun h => by cases h
                  hrv_bits := rfl
                  hrv_lcode := hm.hrv_lcode
                  hrv_dcode := hm.hrv_dcode
                  hrv_lmask := hm.hrv_lmask
                  hrv_dmask := hm.hrv_dmask
                  hrv_last8 := fun h => by cases h
                  hrv_end8 := fun h => by cases h }
              have hent' : LoopEntryOK b m' inPos outPos bits' true false :=
                hent_c.of_eff (Nat.le_trans hent_c.hm_next hm_next') heff_e_c (Nat.le_refl _)
                  (by simpa using hconserve_ce)
                  (fun _ => (hpres' b.ctx.sb b.ctx.hsb_st).trans ((hent_c.hmut_e rfl).2.1 b.ctx.sb b.ctx.hob_sb.symm))
                  (fun h => by
                    have hr := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
                    rw [hr] at h; exact absurd h (by decide))
                  (fun h => hob_eq_m.trans (hent_c.hob_e h))
              exact hk_brk m' rv_c inPos bits' hold' 16191 strmVals stateVals' false hm' hent' (Or.inl rfl)
            · intro h0; exfalso; apply h0; intro heq
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_and, hopv_u32_nat] at this; exact h32 this
          · have h32z : opv &&& 32 = 0 := Classical.not_not.mp h32
            constructor
            · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, hopv_u32_nat]; exact h32z
            · intro _
              rw [vcStmtGen_block_cons_mk]
              have hob_e_some : (b.mEntry.blocks b.ctx.ob).isSome = true := by
                rcases b.hm0.hout_buf with ⟨blk, hb, _⟩; simp [hb]
              have h63_out0_e : b.outPos0 < 2 ^ 63 := by
                rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
                have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
              have hout0_e_nat : (Int64.ofNat b.outPos0).toInt.toNat = b.outPos0 := by
                rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
              have hmut_ob_e' : MemMutRange b.mEntry m b.ctx.ob (Int64.ofNat b.outPos0).toInt.toNat b.ctx.outCap := by
                rwa [hout0_e_nat]
              refine inffast_msg_bad_vc h (rv := rv_c) (str := "invalid literal/length code")
                (by decide) (by decide) (m0 := b.mEntry) (outOff0 := Int64.ofNat b.outPos0)
                hent.hm_next b.hm0.hstrm.lt_nextBlock b.hm0.hout_buf.lt_nextBlock b.hm0.hstate.lt_nextBlock
                b.ctx.hsb_st b.ctx.hob_sb.symm b.ctx.hob_st.symm hob_e_some hmut_ob_e' hcb
                (by have h0 := b.hm0.hstrm; rwa [b.hprog] at h0) b.hm0.hstrm_state
                (by have h0 := b.hm0.hstate; rwa [b.hprog] at h0) b.hm0.hstate_sane
                hm.hrv_strm hm.hrv_state ?_
              intro m' strmVals' stateVals' hm_next' heff_e' hstrm' hstrm_state' hstate'
                hstate_mode' hstate_sane' hmsg' hcb' hpres'
              dsimp only
              rw [List.length_nil, show List.length _ = 27 from rfl,
                  exitBlock_inffastRegs rv_c 27 0 rfl rfl]
              have heff_e_c : LocalEffect b.mEntry m' b.ctx.osInit b.ctx.osInit
                  (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob (Int64.ofNat b.outPos0) b.ctx.outCap b.ctx.stBid)
                  (fun _ => False) (fun _ => False) (fun _ => False) := heff_e'
              have heff' := b.liftEff heff_e_c
              have hp_tags : b.ctx.prog.tags = prog.tags := congrArg Prog.tags b.hprog
              have hob_some_m : (m.blocks b.ctx.ob).isSome = true := by
                rcases hcb with ⟨blk, hb, _⟩; simp [hb]
              have hob_eq_m : m'.blocks b.ctx.ob = m.blocks b.ctx.ob :=
                hpres' b.ctx.ob b.ctx.hob_sb b.ctx.hob_st hob_some_m
              have hm' : InffastMut b.ctx rv_c m' b.ctx.osInit inPos outPos bits' hold' 16209
                  strmVals' stateVals' true false :=
                { hm_next := Nat.le_trans b.hm0.hm_next hm_next'
                  hos := rfl
                  heff := heff'
                  hob_same := fun h => hob_eq_m.trans (hm.hob_same h)
                  hin_bounds := hm.hin_bounds
                  hout_bounds := hm.hout_bounds
                  hbits_bound := by simpa using hbits'_lt32
                  hhold_bound := hhold'_lt
                  hconserve := hconserve_c
                  hmode := Or.inr (Or.inr rfl)
                  hmsg_ok := ⟨fun _ => by
                obtain ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, a10⟩ := hmsg'
                exact ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, Nat.le_trans b.hm0.hm_next a10⟩,
                fun hne => False.elim (hne rfl)⟩
                  hstrm := by rw [hp_tags]; exact hstrm'
                  hstrm_state := hstrm_state'
                  hstate := by rw [hp_tags]; exact hstate'
                  hstate_mode := hstate_mode'
                  hstate_sane := hstate_sane'
                  hin_buf := roByteBuf_of_localEffect_disjoint b.ctx.hin0_buf heff'
                    (not_touches_inffastMutRanges b.ctx.hib_sb b.ctx.hib_ob b.ctx.hib_st)
                  hout_buf := hcb'
                  hback_win := fun hbt hwh => ROByteBuf.blocks_eq (hm.hback_win hbt hwh) hob_eq_m
                  hwin_buf := fun hbf wb hwb hwh => by
                    refine roByteBuf_of_localEffect_disjoint (b.hm0.hwin_buf hbf wb hwb hwh) heff_e_c ?_
                    rcases b.ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb', hwb_st, hwb_ob, _, hwb_sb, _⟩
                    · omega
                    · rw [hwb] at hwb'; cases hwb'
                      exact not_touches_inffastMutRanges hwb_sb hwb_ob hwb_st
                  hrv_strm := hm.hrv_strm
                  hrv_start := hm.hrv_start
                  hrv_state := hm.hrv_state
                  hrv_in := hm.hrv_in
                  hrv_last := hm.hrv_last
                  hrv_out := hm.hrv_out
                  hrv_beg := hm.hrv_beg
                  hrv_end := hm.hrv_end
                  hrv_wsize := hm.hrv_wsize
                  hrv_whave := hm.hrv_whave
                  hrv_wnext := hm.hrv_wnext
                  hrv_window := hm.hrv_window
                  hrv_back := hm.hrv_back
                  hrv_hold := fun _ => rfl
                  hrv_hold8 := fun h => by cases h
                  hrv_bits := rfl
                  hrv_lcode := hm.hrv_lcode
                  hrv_dcode := hm.hrv_dcode
                  hrv_lmask := hm.hrv_lmask
                  hrv_dmask := hm.hrv_dmask
                  hrv_last8 := fun h => by cases h
                  hrv_end8 := fun h => by cases h }
              have hent' : LoopEntryOK b m' inPos outPos bits' true false :=
                hent_c.of_eff hm_next' heff_e_c (Nat.le_refl _) (by simpa using hconserve_ce)
                  (by intro hne; exfalso; apply hne
                      have hr := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
                      simpa using hr)
                  (fun _ => msg_fresh_of_shape hm'.hstrm hmsg')
                  (fun h => hob_eq_m.trans (hent_c.hob_e h))
              exact hk_brk m' rv_c inPos bits' hold' 16209 strmVals' stateVals' false hm' hent' (Or.inr rfl)

theorem inffast_loop_fb_afterBody_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {k : ContPost} {s0 : SymState} (b : LoopFBBase prog s0)
    {m' : Mem} {rv' : InffastRegs} {inPos' outPos' bits' hold' meas0 : Nat}
    {strmVals' stateVals' : FieldVals}
    (hm' : InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
      strmVals' stateVals' true false)
    (hent' : LoopEntryOK b m' inPos' outPos' bits' true true)
    (hmeas_lt : inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < meas0)
    (hk_done : ∀ s, LoopFBDone prog s0 s → k.normal s) :
    vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit } [] [] inffastLoopFBCond
      fun vc _ s3 _ _ =>
        vcBranch vc (inffastLoopFBMeas s3 < meas0 ∧ LoopFBInv prog s0 (inffastLoopFBMeas s3) s3)
          (k.normal s3) := by
  have hin_le' : inPos' ≤ b.ctx.inCap := hm'.hin_bounds.2
  have hout_le' : outPos' ≤ b.ctx.outCap := hm'.hout_bounds.2
  have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
  have hinCap_5 : 5 ≤ b.ctx.inCap := by have := b.ctx.hin0; have := b.ctx.hinCap; omega
  have houtCap_257 : 257 ≤ b.ctx.outCap := by have := b.ctx.hout0; have := b.ctx.outCap_eq; omega
  have hinCap_lt63 : b.ctx.inCap < 2 ^ 63 := by
    rcases b.ctx.hin0_buf with ⟨blk, _, _, _, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have houtCap_lt63 : b.ctx.outCap < 2 ^ 63 := by
    rcases hm'.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hinPos'_64 : (Int64.ofNat inPos').toInt = inPos' := int64_ofNat_toInt (by omega)
  have hlast_64 : (Int64.ofNat (b.ctx.inCap - 5)).toInt = (b.ctx.inCap - 5 : Nat) :=
    int64_ofNat_toInt (by omega)
  have houtPos'_64 : (Int64.ofNat outPos').toInt = outPos' := int64_ofNat_toInt (by omega)
  have hend_64 : (Int64.ofNat (b.ctx.outCap - 257)).toInt = (b.ctx.outCap - 257 : Nat) :=
    int64_ofNat_toInt (by omega)
  have hcmp_in : Sem.evalPtrCmp m' .lt (.ptr b.ctx.ib (Int64.ofNat inPos'))
      (.ptr b.ctx.ib (Int64.ofNat (b.ctx.inCap - 5))) =
      some (.int .i32 (if decide (inPos' < b.ctx.inCap - 5) then 1 else 0)) :=
    hm'.hin_buf.evalPtrCmp_lt hinPos'_64 hlast_64 hin_le' (by omega)
  have hcmp_out : Sem.evalPtrCmp m' .lt (.ptr b.ctx.ob (Int64.ofNat outPos'))
      (.ptr b.ctx.ob (Int64.ofNat (b.ctx.outCap - 257))) =
      some (.int .i32 (if decide (outPos' < b.ctx.outCap - 257) then 1 else 0)) :=
    hm'.hout_buf.evalPtrCmp_lt houtPos'_64 hend_64 hout_le' (by omega)
  dsimp only [inffastLoopFBCond]
  vc_unfold
  rw [InffastRegs.lookup_in, hm'.hrv_in]; vc_unfold
  rw [InffastRegs.lookup_last, hm'.hrv_last]; vc_unfold
  rw [vcBinary_ptr_ptr_lt]; simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, ↓reduceIte]
  rw [hcmp_in]
  by_cases hin_ok : inPos' < b.ctx.inCap - 5
  · simp only [hin_ok, decide_true, ↓reduceIte]; vc_unfold
    constructor
    · intro _
      rw [InffastRegs.lookup_out, hm'.hrv_out]; vc_unfold
      rw [InffastRegs.lookup_end, hm'.hrv_end]; vc_unfold
      rw [vcBinary_ptr_ptr_lt]; simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, ↓reduceIte]
      rw [hcmp_out]
      by_cases hout_ok : outPos' < b.ctx.outCap - 257
      · simp only [hout_ok, decide_true, ↓reduceIte]; vc_unfold
        refine ⟨fun _ => ⟨fun _ => ⟨hmeas_lt, ⟨b, rv', inPos', outPos', bits', hold',
          strmVals', stateVals', true, true, rfl, rfl, hm', hent', (by omega), hout_ok⟩⟩,
          fun h0 => False.elim (h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0))⟩,
          fun h0 => False.elim (h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0))⟩
      · simp only [hout_ok, decide_false, Bool.false_eq_true, ↓reduceIte]; vc_unfold
        refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩⟩
        exact hk_done { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit }
          ⟨b, rv', inPos', outPos', bits', hold', 16200, strmVals', stateVals', true, rfl, hm', hent'⟩
    · intro h0; exfalso; exact h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0)
  · simp only [hin_ok, decide_false, Bool.false_eq_true, ↓reduceIte]; vc_unfold
    have h0eq0 : ¬ ((0 : BitVec IntKind.i32.bits) ≠ 0) := by decide
    simp only [vcBranch, vcTruthy, h0eq0, not_false_eq_true, false_implies, true_implies, true_and]
    exact hk_done { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit }
      ⟨b, rv', inPos', outPos', bits', hold', 16200, strmVals', stateVals', true, rfl, hm', hent'⟩

theorem inffast_loop_fb_body_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost} {s0 s1 : SymState} {n : Nat}
    (hinv : LoopFBInv prog s0 n s1)
    (hk_done : ∀ s, LoopFBDone prog s0 s → k.normal s)
    (hk_brk : ∀ (b : LoopFBBase prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos' outPos' bits' hold' mode' : Nat) (strmVals' stateVals' : FieldVals) (isLive : Bool),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' mode'
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos' bits' true isLive →
      (mode' = 16191 ∨ mode' = 16209) →
      k.normal { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_goto_len : ∀ (b : LoopFBBase prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos0_it inPos' outPos' bits' hold' idx' : Nat) (hereOff' : Int64)
      (strmVals' stateVals' : FieldVals),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos' bits' true true →
      inPos0_it ≤ b.ctx.inCap - 6 → outPos' < b.ctx.outCap - 257 →
      inPos0_it ≤ inPos' → inPos' ≤ inPos0_it + 2 →
      (if idx' < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits' →
      8 * ((inPos' - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)) →
      idx' < b.ctx.lcnt →
      hereOff'.toInt = b.ctx.lcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.lcBid hereOff' →
      inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < n →
      DolenFBInv prog s0 (inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_goto_dist : ∀ (b : LoopFBBase prog s0) (m' : Mem) (rv' : InffastRegs)
      (inPos0_it inPos' outPos' bits' hold' len' idx' : Nat) (hereOff' : Int64)
      (strmVals' stateVals' : FieldVals),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos' bits' true true →
      inPos0_it ≤ b.ctx.inCap - 6 → outPos' < b.ctx.outCap - 257 →
      inPos0_it ≤ inPos' → inPos' ≤ inPos0_it + 5 →
      3 ≤ len' → len' ≤ 258 →
      (if idx' < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits' →
      8 * ((inPos' - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) →
      idx' < b.ctx.dcnt →
      hereOff'.toInt = b.ctx.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len') →
      inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < n →
      DodistFBInv prog s0 (inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩)
        { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit }) :
    let afterBody := fun s2 =>
      vcExprR prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
        s2 [] [] inffastLoopFBCond fun vc _ s3 _ _ =>
          vcBranch vc (inffastLoopFBMeas s3 < n ∧ LoopFBInv prog s0 (inffastLoopFBMeas s3) s3)
            (k.normal s3)
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv retTy
      { normal := afterBody, onBreak := k.normal, onContinue := afterBody, onReturn := k.onReturn,
        onGoto := fun lbl s3 =>
          match ([("dolen", DolenFBInv prog), ("dodist", DodistFBInv prog)]).lookup lbl with
          | some GSpec => inffastLoopFBMeas s3 < n ∧ GSpec s0 (inffastLoopFBMeas s3) s3
          | none =>
            AnnStmt.annHasLabel lbl inffastLoopFBBodyAnn = false ∧
              k.onGoto lbl s3 }
      s1 inffastLoopFBBodyAnn := by
  rcases hinv with ⟨b, rv, inPos, outPos, bits, hold, strmVals, stateVals, madeProg, madeProgLoop,
    hs1_eq, hn_eq, hm, hent, hin_le6, hout_lt257⟩
  rcases s1 with ⟨s1_regs, s1_stk, m, s1_os⟩
  dsimp only at hs1_eq hn_eq ⊢
  injection hs1_eq with hs1_regs hs1_stk _ hs1_os
  subst hs1_regs hs1_stk hs1_os
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
  have hhold_lt : hold < 2 ^ 64 := hm.hhold_bound
  have hn_val : n = 8 * (b.ctx.inCap - inPos) + bits := by
    rw [hn_eq, inffastLoopFBMeas_eq hm.hin_bounds.2 hbits_lt32 hm.hrv_in hm.hrv_last hm.hrv_bits]
  have hmut_ob0 : MemMutRange b.ctx.mInit m b.ctx.ob b.ctx.outOff0.toInt.toNat b.ctx.outCap :=
    b.hmut_ob0.trans (hent.memMut_ob.widen b.hm0.hout_bounds.1 (Nat.le_refl _))
  have hlc_ptr : CodeTableValid prog.tags m (.ptr b.ctx.lcBid b.ctx.lcOff) b.ctx.lenbits b.ctx.lcnt false := by
    have hlc0 : CodeTableValid prog.tags b.ctx.mInit b.ctx.lcodeVal b.ctx.lenbits b.ctx.lcnt false := by
      have h0 := b.ctx.hlc; rwa [b.hprog] at h0
    rw [b.ctx.hlcodeVal] at hlc0
    exact codeTableValid_of_memMut_ne hlc0 rfl b.ctx.hlc_ne_ob hmut_ob0
  dsimp only [inffastLoopFBBodyAnn, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map, List.cons_append, List.nil_append]
  rw [vcStmtGen_block_cons_mk]
  -- `[0]` `inffastRefillFB2Stmt`
  refine inffast_refill_fb2_vc hm.hin_buf hm.hin_bounds.1 (by omega)
    (fun _ => by have := b.ctx.hin0; have := b.ctx.hinCap; omega) hm.hrv_in (hm.hrv_hold rfl) hm.hrv_bits ?_
  intro hold1_bv
  let inPos1 := if bits < 15 then inPos + 2 else inPos
  let bits1 := if bits < 15 then bits + 16 else bits
  let hold1 := hold1_bv.toNat
  have hhold1_lt : hold1 < 2 ^ 64 := BitVec.isLt _
  have hhold1_bv : hold1_bv = BitVec.ofNat IntKind.u64.bits hold1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold1_lt]; rfl
  rw [hhold1_bv]
  have hin1_ge : inPos ≤ inPos1 := by dsimp [inPos1]; split <;> omega
  have hin1_le : inPos1 ≤ inPos + 2 := by dsimp [inPos1]; split <;> omega
  have hb1_ge15 : 15 ≤ bits1 := by dsimp [bits1]; split <;> omega
  have hb1_lt32 : bits1 < 32 := by dsimp [bits1]; split <;> omega
  have hpot1 : 8 * ((inPos1 - inPos : Nat) : Int) - (bits1 : Int) ≤ 0 := by
    dsimp [inPos1, bits1]; split <;> omega
  have hcons1 : 8 * (inPos1 : Int) - (bits1 : Int) ≥
      8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + (if madeProg then 1 else 0) := by
    have := hm.hconserve
    dsimp [inPos1, bits1]; split <;> omega
  have hcons1_e : 8 * (inPos1 : Int) - (bits1 : Int) ≥
      8 * (b.inPos0 : Int) - (b.bits0 : Int) + (if madeProgLoop then 1 else 0) := by
    have := hent.hconserve
    dsimp [inPos1, bits1]; split <;> omega
  have hmeas1 : 8 * (b.ctx.inCap - inPos1) + bits1 = 8 * (b.ctx.inCap - inPos) + bits := by
    have := b.ctx.hin0; have := b.ctx.hinCap
    dsimp [inPos1, bits1]; split <;> omega
  -- `[1]` `here = lcode + (hold & lmask);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  rw [InffastRegs.lookup_lcode, hm.hrv_lcode, b.ctx.hlcodeVal]; vc_unfold
  rw [InffastRegs.lookup_hold]; vc_unfold
  have hlmask_u32 : b.ctx.lmask = BitVec.ofNat IntKind.u32.bits (2 ^ b.ctx.lenbits - 1) := b.ctx.hlmask
  rw [InffastRegs.lookup_lmask, hm.hrv_lmask, hlmask_u32]; vc_unfold
  let lmBv := BitVec.ofNat IntKind.u64.bits hold1 &&&
    BitVec.ofInt IntKind.u64.bits ((BitVec.ofNat IntKind.u32.bits (2 ^ b.ctx.lenbits - 1)).toNat : Int)
  have hlm_nat : lmBv.toNat = hold1 % 2 ^ b.ctx.lenbits :=
    bv_u64_bitAnd_u32_mask_eq b.ctx.hlbits.2.1
  have hlm_lt_root : lmBv.toNat < 2 ^ b.ctx.lenbits := by
    rw [hlm_nat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  let idx_l := lmBv.toNat
  have hidx_l_lt : idx_l < b.ctx.lcnt := by have := b.ctx.hlbits.2.2; omega
  let lHereOff := Int64.ofInt (b.ctx.lcOff.toInt + (idx_l * 4 : Nat))
  have hadd_l : Sem.applyBinary zlibPointerConfig prog.tags m .add
      (.ptr b.ctx.lcBid b.ctx.lcOff) codeConstPtrTy (.int .u64 lmBv) (.int .u64) =
      some (.ptr b.ctx.lcBid lHereOff, codeConstPtrTy.unqual) := by
    refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
    exact evalPtrAdd_codeTable hlc_ptr (by omega) rfl
  rw [hadd_l]; vc_unfold
  rw [InffastRegs.lookup_here]; vc_unfold
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_here]
  -- `[2]` `.labelStmt "dolen" .nop`
  dsimp only
  rw [vcStmtListGen_cons_nonempty
        (by dsimp [AnnStmt.ofCStmtWithStack, inffastDolenFBTailAnn]; exact List.cons_ne_nil _ _),
    vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk]
  dsimp only
  rw [← b.ctx.hlcodeVal, ← hm.hrv_lcode, ← hlmask_u32, ← hm.hrv_lmask]
  let rv_l : InffastRegs :=
    { { { { rv with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos1) }
        with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold1) }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits1) }
        with here := .ptr b.ctx.lcBid lHereOff }
  have hm_l : InffastMut b.ctx rv_l m b.ctx.osInit inPos1 outPos bits1 hold1 16200
      strmVals stateVals madeProg false :=
    { hm with
      hin_bounds := ⟨by have := hm.hin_bounds.1; omega, by have := b.ctx.hin0; have := b.ctx.hinCap; omega⟩
      hbits_bound := by simpa using hb1_lt32
      hhold_bound := hhold1_lt
      hconserve := hcons1
      hrv_in := rfl
      hrv_hold := fun _ => rfl
      hrv_hold8 := fun h => by cases h
      hrv_bits := rfl }
  have hlHereOff_toInt : lHereOff.toInt = b.ctx.lcOff.toInt + (idx_l * 4 : Nat) := by
    rcases hlc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
    have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
    have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
    exact int64_ofInt_toInt (by omega) (by omega)
  have hbits_l_root : (if idx_l < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits1 := by
    dsimp only [idx_l]; simp only [hlm_lt_root, ↓reduceIte]; omega
  have hpot_l : 8 * ((inPos1 - inPos : Nat) : Int) - (bits1 : Int) ≤
      (if idx_l < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)) := by
    dsimp only [idx_l]; simp only [hlm_lt_root, ↓reduceIte]; omega
  have hent_l : LoopEntryOK b m inPos1 outPos bits1 madeProgLoop true :=
    hent.with_in_bits hin1_ge hcons1_e
  refine inffast_dolen_fb_vc h userExt b (rv := rv_l) hm_l hent_l hin_le6 hout_lt257
    hin1_ge hin1_le hbits_l_root hpot_l hidx_l_lt hlHereOff_toInt rfl ?_ ?_ ?_ ?_
  · intro m' rv' inPos' outPos' bits' hold' hm' hent' hin'_ge hin'_le hout'_ge hout'_le hmeas'
    dsimp only
    rw [show List.length rv.toEnv = 27 from rfl,
        exitBlock_inffastRegs rv' 27 0 rfl rfl]
    have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
    have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < n := by
      rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
          hn_val]; omega
    exact inffast_loop_fb_afterBody_vc h userExt b hm' hent' hmeas_lt' hk_done
  · intro m' rv' inPos' bits' hold' mode' strmVals' stateVals' isLive hm' hent' hmode'
    dsimp only
    rw [show List.length rv.toEnv = 27 from rfl,
        exitBlock_inffastRegs rv' 27 0 rfl rfl]
    exact hk_brk b m' rv' inPos' outPos bits' hold' mode' strmVals' stateVals' isLive hm' hent' hmode'
  · intro rv' bits' hold' idx' hereOff' hm' hent' hbits'_root hpot' hidx'_lt hhereOff'_toInt
      hrv'_here hmeas'
    dsimp only
    rw [show List.length rv.toEnv = 27 from rfl,
        exitBlock_inffastRegs rv' 27 0 rfl rfl]
    have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
    have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m, b.ctx.osInit⟩ < n := by
      rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
          hn_val]; omega
    exact ⟨hmeas_lt', hk_goto_len b m rv' inPos inPos1 outPos bits' hold' idx' hereOff'
      strmVals stateVals hm' hent' hin_le6 hout_lt257 hin1_ge hin1_le hbits'_root hpot'
      hidx'_lt hhereOff'_toInt hrv'_here hmeas_lt'⟩
  · intro rv' inPos' bits' hold' len' idx' hereOff' hm' hent' hin'_ge hin'_le hlen'_ge hlen'_le
      hbits'_root hpot' hidx'_lt hhereOff'_toInt hrv'_here hrv'_len hmeas'
    dsimp only
    rw [show List.length rv.toEnv = 27 from rfl,
        exitBlock_inffastRegs rv' 27 0 rfl rfl]
    have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
    have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m, b.ctx.osInit⟩ < n := by
      rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
          hn_val]; omega
    exact ⟨hmeas_lt', hk_goto_dist b m rv' inPos inPos' outPos bits' hold' len' idx' hereOff'
      strmVals stateVals hm' hent' hin_le6 hout_lt257 (by omega) hin'_le hlen'_ge hlen'_le hbits'_root
      hpot' hidx'_lt hhereOff'_toInt hrv'_here hrv'_len hmeas_lt'⟩

theorem inflate_fast_loop_fb_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k : ContPost}
    (ctx : InffastCtx) (init : InffastInitState ctx)
    (hprog : ctx.prog = prog)
    {mEntry : Mem} {rv0 : InffastRegs}
    {inPos0 outPos0 bits0 hold0 : Nat} {strmVals0 stateVals0 : FieldVals} {madeProg0 : Bool}
    (hm0 : InffastMut ctx rv0 mEntry ctx.osInit inPos0 outPos0 bits0 hold0 16200
      strmVals0 stateVals0 madeProg0 false)
    (hmut_ob0 : MemMutRange ctx.mInit mEntry ctx.ob ctx.outOff0.toInt.toNat ctx.outCap)
    (hin0_le6 : inPos0 ≤ ctx.inCap - 6)
    (hout0_lt257 : outPos0 < ctx.outCap - 257)
    (hk_done : ∀ (rv' : InffastRegs) (m' : Mem) (inPos' outPos' bits' hold' mode' : Nat)
      (strmVals' stateVals' : FieldVals),
      InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' mode' strmVals' stateVals' true false →
      k.normal { regs := rv'.toEnv, stack := [], mem := m', os := ctx.osInit }) :
    vcStmtGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k { regs := rv0.toEnv, stack := [], mem := mEntry, os := ctx.osInit }
      (inffastLoopFBAnn prog) := by
  let s0 : SymState := { regs := rv0.toEnv, stack := [], mem := mEntry, os := ctx.osInit }
  let b0 : LoopFBBase prog s0 :=
    { ctx := ctx
      init := init
      mEntry := mEntry
      rv0 := rv0
      inPos0 := inPos0
      outPos0 := outPos0
      bits0 := bits0
      hold0 := hold0
      strmVals0 := strmVals0
      stateVals0 := stateVals0
      madeProg0 := madeProg0
      hprog := hprog
      hm0 := hm0
      hmut_ob0 := hmut_ob0
      hs0_eq := rfl
      hin0_le6 := hin0_le6
      hout0_lt257 := hout0_lt257 }
  have hinit : LoopFBInv prog s0 (inffastLoopFBMeas s0) s0 :=
    ⟨b0, rv0, inPos0, outPos0, bits0, hold0, strmVals0, stateVals0, madeProg0, false,
      rfl, rfl, hm0, LoopEntryOK.refl b0, hin0_le6, hout0_lt257⟩
  have hk_done' : ∀ s, LoopFBDone prog s0 s → k.normal s := by
    intro s hd
    rcases hd with ⟨b, rv', inPos', outPos', bits', hold', mode', strmVals', stateVals', _isLive,
      hs_eq, hm', hent'⟩
    rcases s with ⟨sr, sstk, sm, sos⟩
    dsimp only at hs_eq ⊢
    injection hs_eq with hsr hsstk hmem_eq hsos
    subst hsr hsstk hsos
    have hm_ctx := InffastMut.rectx_of_entry hprog rfl hm0 hent' hm'
    have hos_eq : b.ctx.osInit = ctx.osInit := by
      have hs := b.hs0_eq; dsimp only [s0] at hs; injection hs with _ _ _ hos; exact hos.symm
    rw [hos_eq] at hm_ctx
    rw [hos_eq]
    exact hk_done rv' sm inPos' outPos' bits' hold' mode' strmVals' stateVals' hm_ctx
  dsimp only [inffastLoopFBAnn]
  refine vcStmtGen_doWhileGotos_two_intro
    findGotoAnn_dolen_loopFB
    findGotoAnn_dodist_loopFB
    hinit ?_ ?_ ?_
  · intro n s1 hinv
    refine inffast_loop_fb_body_vc h userExt hinv hk_done'
      (fun b m' rv' inPos' outPos' bits' hold' mode' strmVals' stateVals' isLive hm' hent' hmode' =>
        hk_done' _ ⟨b, rv', inPos', outPos', bits', hold', mode', strmVals', stateVals', isLive, rfl, hm', hent'⟩)
      (fun b m' rv' inPos0_it inPos' outPos' bits' hold' idx' hereOff' strmVals' stateVals'
        hm' hent' hin0' hout' hin_ge' hin_le' hbits_ge' hpot' hidx_lt' hhereOff' hrv_here' hmeas' =>
        ⟨b, rv', inPos0_it, inPos', outPos', bits', hold', idx', hereOff', strmVals', stateVals',
          true, true, rfl, rfl, hm', hent', hin0', hout', hin_ge', hin_le', hbits_ge', hpot', hidx_lt',
          hhereOff', hrv_here'⟩)
      (fun b m' rv' inPos0_it inPos' outPos' bits' hold' len' idx' hereOff' strmVals' stateVals'
        hm' hent' hin0' hout' hin_ge' hin_le' hlen_ge' hlen_le' hbits_ge' hpot' hidx_lt' hhereOff'
        hrv_here' hrv_len' hmeas' =>
        ⟨b, rv', inPos0_it, inPos', outPos', bits', hold', len', idx', hereOff', strmVals',
          stateVals', rfl, rfl, hm', hent', hin0', hout', hin_ge', hin_le', hlen_ge', hlen_le',
          hrv_len', hbits_ge', hpot', hidx_lt', hhereOff', hrv_here'⟩)
  · intro n sG hg1
    rcases hg1 with ⟨b, rv, inPos0_it, inPos, outPos, bits, hold, idx, hereOff, strmVals,
      stateVals, madeProg, madeProgLoop, hsG_eq, hn_eq, hm, hent, hin0_le6_it, hout_lt257_it,
      hin_ge_it, hin_le_it, hbits_ge, hpot, hidx_lt, hhereOff, hrv_here⟩
    rcases sG with ⟨sG_regs, sG_stk, m, sG_os⟩
    dsimp only at hsG_eq hn_eq ⊢
    injection hsG_eq with hsG_regs hsG_stk _ hsG_os
    subst hsG_regs hsG_stk hsG_os
    have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
    have hn_val : n = 8 * (b.ctx.inCap - inPos) + bits := by
      rw [hn_eq, inffastLoopFBMeas_eq hm.hin_bounds.2 hbits_lt32 hm.hrv_in hm.hrv_last hm.hrv_bits]
    rw [vcStmtGen_nop_mk]
    simp only [vcFramesCont]
    rw [show List.length _ = 27 from rfl]
    refine inffast_dolen_fb_vc h userExt b hm hent hin0_le6_it hout_lt257_it hin_ge_it hin_le_it
      hbits_ge hpot hidx_lt hhereOff hrv_here ?_ ?_ ?_ ?_
    · intro m' rv' inPos' outPos' bits' hold' hm' hent' hin'_ge hin'_le hout'_ge hout'_le hmeas'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
      have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < n := by
        rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
            hn_val]; omega
      exact inffast_loop_fb_afterBody_vc h userExt b hm' hent' hmeas_lt' hk_done'
    · intro m' rv' inPos' bits' hold' mode' strmVals' stateVals' isLive hm' hent' _
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_done' _ ⟨b, rv', inPos', outPos, bits', hold', mode', strmVals', stateVals', isLive, rfl, hm', hent'⟩
    · intro rv' bits' hold' idx' hereOff' hm' hent' hbits'_root hpot' hidx'_lt hhereOff'_toInt
        hrv'_here hmeas'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
      have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m, b.ctx.osInit⟩ < n := by
        rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
            hn_val]; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos0_it, inPos, outPos, bits', hold', idx', hereOff',
        strmVals, stateVals, true, true, rfl, rfl, hm', hent', hin0_le6_it, hout_lt257_it,
        hin_ge_it, hin_le_it, hbits'_root, hpot', hidx'_lt, hhereOff'_toInt, hrv'_here⟩⟩
    · intro rv' inPos' bits' hold' len' idx' hereOff' hm' hent' hin'_ge hin'_le hlen'_ge hlen'_le
        hbits'_root hpot' hidx'_lt hhereOff'_toInt hrv'_here hrv'_len hmeas'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
      have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m, b.ctx.osInit⟩ < n := by
        rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
            hn_val]; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos0_it, inPos', outPos, bits', hold', len', idx', hereOff',
        strmVals, stateVals, rfl, rfl, hm', hent', hin0_le6_it, hout_lt257_it, (by omega), hin'_le,
        hlen'_ge, hlen'_le, hrv'_len, hbits'_root, hpot', hidx'_lt, hhereOff'_toInt, hrv'_here⟩⟩
  · intro n sG hg2
    rcases hg2 with ⟨b, rv, inPos0_it, inPos, outPos, bits, hold, len, idx, hereOff, strmVals,
      stateVals, hsG_eq, hn_eq, hm, hent, hin0_le6_it, hout_lt257_it, hin_ge_it, hin_le_it,
      hlen_ge, hlen_le, hrv_len, hbits_ge, hpot, hidx_lt, hhereOff, hrv_here⟩
    rcases sG with ⟨sG_regs, sG_stk, m, sG_os⟩
    dsimp only at hsG_eq hn_eq ⊢
    injection hsG_eq with hsG_regs hsG_stk _ hsG_os
    subst hsG_regs hsG_stk hsG_os
    have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
    have hn_val : n = 8 * (b.ctx.inCap - inPos) + bits := by
      rw [hn_eq, inffastLoopFBMeas_eq hm.hin_bounds.2 hbits_lt32 hm.hrv_in hm.hrv_last hm.hrv_bits]
    rw [vcStmtGen_nop_mk]
    simp only [vcFramesCont]
    rw [show List.length _ = 27 from rfl]
    refine inffast_dodist_fb_vc h userExt b hm hent hin0_le6_it hout_lt257_it hin_ge_it hin_le_it
      hlen_ge hlen_le hbits_ge hpot hidx_lt hhereOff hrv_here hrv_len ?_ ?_ ?_
    · intro m' rv' inPos' outPos' bits' hold' hm' hent' hin'_ge hin'_le hout'_ge hout'_le hmeas'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl,
          exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
      have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m', b.ctx.osInit⟩ < n := by
        rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
            hn_val]; omega
      exact inffast_loop_fb_afterBody_vc h userExt b hm' hent' hmeas_lt' hk_done'
    · intro m' rv' inPos' bits' hold' strmVals' stateVals' isLive hm' hent'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl,
          exitBlock_inffastRegs rv' 27 0 rfl rfl]
      exact hk_done' _ ⟨b, rv', inPos', outPos, bits', hold', 16209, strmVals', stateVals', isLive, rfl, hm', hent'⟩
    · intro rv' bits' hold' idx' hereOff' hm' hent' hbits'_root hpot' hidx'_lt hhereOff'_toInt
        hrv'_here hrv'_len hmeas'
      dsimp only
      rw [List.length_nil, exitBlock_inffastRegs rv' 27 0 rfl rfl,
          exitBlock_inffastRegs rv' 27 0 rfl rfl]
      have hbits'_lt32 : bits' < 32 := by have := hm'.hbits_bound; simpa using this
      have hmeas_lt' : inffastLoopFBMeas ⟨rv'.toEnv, [], m, b.ctx.osInit⟩ < n := by
        rw [inffastLoopFBMeas_eq hm'.hin_bounds.2 hbits'_lt32 hm'.hrv_in hm'.hrv_last hm'.hrv_bits,
            hn_val]; omega
      exact ⟨hmeas_lt', ⟨b, rv', inPos0_it, inPos, outPos, bits', hold', len, idx', hereOff',
        strmVals, stateVals, rfl, rfl, hm', hent', hin0_le6_it, hout_lt257_it, hin_ge_it, hin_le_it,
        hlen_ge, hlen_le, hrv'_len, hbits'_root, hpot', hidx'_lt, hhereOff'_toInt, hrv'_here⟩⟩

end Zlib.Proof

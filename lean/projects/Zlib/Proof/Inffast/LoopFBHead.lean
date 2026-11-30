import Zlib.Proof.Inffast.LoopFBCopyB

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

/-! ### Chunk C: `[43]` Fallback Main Loop (`inffastLoopFBStmt`) -/

theorem inffast_consume_here_bits_fb_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {cBid : BlockId} {hereOff : Int64} {opv bitsv valv hold bits : Nat}
    {stmtRest : List AnnStmt}
    (hbitsv_ge : 1 ≤ bitsv) (hbitsv_le : bitsv ≤ 15) (hbits_ge : bitsv ≤ bits) (hbits_lt : bits < 64)
    (hopv_lt : opv < 256) (_hvalv_lt : valv < 65536)
    (hrv_here : rv.here = .ptr cBid hereOff)
    (hrv_hold : rv.hold = .int .u64 (BitVec.ofNat IntKind.u64.bits hold))
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hst_here : StructAt prog.tags m cBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))))
    (hk : ∀ hold' bits',
      hold' < 2 ^ 64 →
      bits' = bits - bitsv →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
            with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold') }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmtList
        [ .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "bits")))),
          .expr (.assign .shrEq (.var "hold") (.var "op")),
          .expr (.assign .subEq (.var "bits") (.var "op")),
          .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.arrow (.var "here") "op")))) ] ++ stmtRest) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hcode_ok : StructLayoutOK prog.tags codeCTySchema := htags ▸ codeCTyLayoutOK
  dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack, List.cons_append, List.nil_append]
  -- `[0]` `op = (unsigned)(here->bits);`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_op]; vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  refine StructAt.vc_read_match_by_mem hst_here (fd := ⟨"bits", 1, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h; cases h) rfl ?_
  rw [InffastRegs.lookup_op]
  vc_unfold
  have hbitsv_u32 : BitVec.ofInt IntKind.u32.bits
      ((BitVec.ofNat IntKind.u8.bits bitsv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits bitsv := by
    apply BitVec.eq_of_toNat_eq
    have hu8_bits : IntKind.u8.bits = 8 := rfl
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu8_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hbitsv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op]
  -- `[1]` `hold >>= op;`
  rw [vcStmtListGen_expr_cons]; vc_unfold
  rw [InffastRegs.lookup_hold]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_hold, hrv_hold]; vc_unfold
  have hbitsv_nat : (BitVec.ofNat IntKind.u32.bits bitsv).toNat = bitsv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  rw [hbitsv_nat]
  simp only [Int.toNat_natCast]
  let hold' := (BitVec.ofNat IntKind.u64.bits hold >>> bitsv).toNat
  have hhold'_lt : hold' < 2 ^ 64 := BitVec.isLt _
  have hhold'_bv : (BitVec.ofNat IntKind.u64.bits hold >>> bitsv) =
      BitVec.ofNat IntKind.u64.bits hold' := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold'_lt]; rfl
  rw [hhold'_bv]
  refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_hold]
  -- `[2]` `bits -= op;`
  rw [vcStmtListGen_expr_cons]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  rw [InffastRegs.lookup_bits]; vc_unfold
  have hbits_sub : BitVec.ofNat IntKind.u32.bits bits - BitVec.ofNat IntKind.u32.bits bitsv =
      BitVec.ofNat IntKind.u32.bits (bits - bitsv) := by
    have hrhs : (BitVec.ofNat IntKind.u32.bits (bits - bitsv)).toNat = bits - bitsv := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hb_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hb_nat, hbitsv_nat, hrhs, hu32_bits,
      show 2 ^ 32 - bitsv + bits = 2 ^ 32 + (bits - bitsv) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbits_sub]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_bits]
  -- `[3]` `op = (unsigned)(here->op);`
  rw [vcStmtListGen_expr_any]; vc_unfold_to_loop
  rw [InffastRegs.lookup_op]; vc_unfold_to_loop
  rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_here, hrv_here]
  dsimp only [vcVarCont_some]
  simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨by decide, ?_⟩
  dsimp only [codeConstPtrTy, CTy.decay, CTy.unqual]
  rw [← fieldLayout?_unqual]
  dsimp only [CTy.unqual]
  rw [fieldLayout?_unqual]
  rw [StructLayoutOK.fieldLayout?_some hcode_ok (sty := codeCTy)
    (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl]
  dsimp only
  refine StructAt.vc_read_match_by_mem hst_here (fd := ⟨"op", 0, .int .u8, 1, 1⟩)
    (by simp [codeCTySchema, codeSchema]) rfl rfl (by decide)
    (by intro _ h; cases h) rfl ?_
  rw [InffastRegs.lookup_op]
  vc_unfold
  have hopv_u32 : BitVec.ofInt IntKind.u32.bits
      ((BitVec.ofNat IntKind.u8.bits opv).toNat : Int) =
      BitVec.ofNat IntKind.u32.bits opv := by
    apply BitVec.eq_of_toNat_eq
    have hu8_bits : IntKind.u8.bits = 8 := rfl
    simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu8_bits, hu32_bits]
    rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hopv_u32]
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
  rw [InffastRegs.set_op, ← hrv_here]
  exact hk hold' (bits - bitsv) hhold'_lt rfl

theorem InffastMut.step_fb {ctx : InffastCtx} {rv rv' : InffastRegs} {m m' : Mem}
    {os : OSState} {inPos outPos bits hold inPos' outPos' bits' hold' : Nat}
    {strmVals stateVals : FieldVals} {madeProg madeProg' : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold 16200 strmVals stateVals madeProg false)
    (hmut : MemMutRange m m' ctx.ob outPos outPos')
    (hcb' : CursorBuf m' ctx.ob ctx.begPos outPos' ctx.outCap)
    (hin_le' : inPos ≤ inPos') (hin_cap' : inPos' ≤ ctx.inCap)
    (hout_le' : outPos ≤ outPos') (hout_cap' : outPos' ≤ ctx.outCap)
    (hbits_lt' : bits' < 32) (hhold_lt' : hold' < 2 ^ 64)
    (hconserve' : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (ctx.inOff0.toInt : Int) - (ctx.bits0 : Int) + (if madeProg' then 1 else 0))
    (hrv_strm' : rv'.strm = .ptr ctx.sb ctx.soff)
    (hrv_start' : rv'.start = .int .u32 ctx.start)
    (hrv_state' : rv'.state = .ptr ctx.stBid 0)
    (hrv_in' : rv'.inPtr = .ptr ctx.ib (Int64.ofNat inPos'))
    (hrv_last' : rv'.lastPtr = .ptr ctx.ib (Int64.ofNat (ctx.inCap - 5)))
    (hrv_out' : rv'.outPtr = .ptr ctx.ob (Int64.ofNat outPos'))
    (hrv_beg' : rv'.begPtr = .ptr ctx.ob (Int64.ofNat ctx.begPos))
    (hrv_end' : rv'.endPtr = .ptr ctx.ob (Int64.ofNat (ctx.outCap - 257)))
    (hrv_wsize' : rv'.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wsize))
    (hrv_whave' : rv'.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.whave))
    (hrv_wnext' : rv'.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wnext))
    (hrv_window' : rv'.window = ctx.winVal)
    (hrv_back' : rv'.back = .int .i32 (if ctx.back then 1 else 0))
    (hrv_hold' : rv'.hold = .int .u64 (BitVec.ofNat IntKind.u64.bits hold'))
    (hrv_bits' : rv'.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits'))
    (hrv_lcode' : rv'.lcode = ctx.lcodeVal)
    (hrv_dcode' : rv'.dcode = ctx.dcodeVal)
    (hrv_lmask' : rv'.lmask = .int .u32 ctx.lmask)
    (hrv_dmask' : rv'.dmask = .int .u32 ctx.distmask) :
    InffastMut ctx rv' m' os inPos' outPos' bits' hold' 16200 strmVals stateVals madeProg' false := by
  have hout0_le := hm.hout_bounds.1
  have hout0_le' : ctx.outOff0.toInt.toNat ≤ outPos' := by omega
  have hmut_wide : MemMutRange m m' ctx.ob ctx.outOff0.toInt.toNat ctx.outCap :=
    hmut.widen hout0_le hout_cap'
  have hob_m_some : (m.blocks ctx.ob).isSome = true := by
    rcases hm.hout_buf with ⟨blk, hb, _⟩; simp [hb]
  have heff' : LocalEffect ctx.mInit m' ctx.osInit os
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    LocalEffect.step_memMutRange hm.heff hmut_wide hob_m_some ctx.mutRanges_touches_ob
      (fun i hi1 hi2 => ctx.mutRanges_in_ob hi1 hi2)
  exact
    { hm_next := Nat.le_trans hm.hm_next hmut.1
      hos := hm.hos
      heff := heff'
      hin_bounds := ⟨Nat.le_trans hm.hin_bounds.1 hin_le', hin_cap'⟩
      hout_bounds := ⟨hout0_le', hout_cap'⟩
      hbits_bound := by simpa using hbits_lt'
      hhold_bound := hhold_lt'
      hconserve := hconserve'
      hmode := hm.hmode
      hmsg_ok := ⟨(fun hbad => nomatch hbad),
        fun hne => (readField?_blocks_eq_same (hmut_wide.2.1 ctx.sb ctx.hob_sb.symm)).trans (hm.hmsg_ok.2 hne)⟩
      hob_same := fun h => (MemMutRange.blocks_eq_of_empty hmut (by omega) hob_m_some).trans (hm.hob_same (by omega))
      hstrm := hm.hstrm.of_memMut_ne hmut_wide ctx.hob_sb.symm
      hstrm_state := hm.hstrm_state
      hstate := hm.hstate.of_memMut_ne hmut_wide ctx.hob_st.symm
      hstate_mode := hm.hstate_mode
      hstate_sane := hm.hstate_sane
      hin_buf := ROByteBuf.of_memMut_ne hm.hin_buf hmut_wide ctx.hib_ob
      hout_buf := hcb'
      hback_win := fun hbt hwh => by
        rcases hm.hout_buf with ⟨_, _, _, hbeg_le, _⟩
        exact roByteBuf_of_cursorBuf_mut hcb' hmut hbeg_le (hm.hback_win hbt hwh)
      hwin_buf := fun hbf wb hwb hwh => by
        rcases ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb', _, hwb_ob, _⟩
        · omega
        · rw [hwb] at hwb'; cases hwb'
          exact ROByteBuf.of_memMut_ne (hm.hwin_buf hbf wb hwb hwh) hmut_wide hwb_ob
      hrv_strm := hrv_strm'
      hrv_start := hrv_start'
      hrv_state := hrv_state'
      hrv_in := hrv_in'
      hrv_last := hrv_last'
      hrv_out := hrv_out'
      hrv_beg := hrv_beg'
      hrv_end := hrv_end'
      hrv_wsize := hrv_wsize'
      hrv_whave := hrv_whave'
      hrv_wnext := hrv_wnext'
      hrv_window := hrv_window'
      hrv_back := hrv_back'
      hrv_hold := fun _ => hrv_hold'
      hrv_hold8 := fun h => by cases h
      hrv_bits := hrv_bits'
      hrv_lcode := hrv_lcode'
      hrv_dcode := hrv_dcode'
      hrv_lmask := hrv_lmask'
      hrv_dmask := hrv_dmask'
      hrv_last8 := fun h => by cases h
      hrv_end8 := fun h => by cases h }

theorem InffastMut.copy_win_args {ctx : InffastCtx} {rv : InffastRegs} {m : Mem}
    {os : OSState} {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {madeProg : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals madeProg false) :
    ctx.wnext ≤ ctx.whave ∧ ctx.whave ≤ ctx.wsize ∧
    (ctx.wnext < ctx.whave → ctx.whave = ctx.wsize) ∧
    (ctx.whave = 0 ∨ ∃ wb winOff,
      ROByteBuf m wb winOff (winOff + ctx.whave) ∧
      rv.window = .ptr wb (Int64.ofNat winOff) ∧
      winOff + ctx.wsize < 2 ^ 63) := by
  by_cases hbt : ctx.back = true
  · rcases ctx.hback_spec.2 hbt with ⟨hwin, _, hwn0, hws_eq, hwh_cases⟩
    have hwh_le : ctx.whave ≤ ctx.wsize := by
      rcases hwh_cases with h0 | ⟨heq, _⟩ <;> omega
    have hwn_le : ctx.wnext ≤ ctx.whave := by omega
    have hwh_imp : ctx.wnext < ctx.whave → ctx.whave = ctx.wsize := by
      intro hlt; rcases hwh_cases with h0 | ⟨heq, _⟩ <;> omega
    refine ⟨hwn_le, hwh_le, hwh_imp, ?_⟩
    rcases hwh_cases with h0 | ⟨heq, _⟩
    · exact Or.inl h0
    · refine Or.inr ⟨ctx.ob, ctx.begPos, ?_, hm.hrv_window.trans hwin, ?_⟩
      · simpa [heq] using hm.hback_win hbt heq
      · have h63 : ctx.outCap < 2 ^ 63 := by
          rcases hm.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
        have := ctx.houtCap; omega
  · have hbf : ctx.back = false := Bool.eq_false_iff.mpr hbt
    rcases ctx.hback_spec.1 hbf with
        ⟨_, hws0, hwh0, hwn0⟩ |
        ⟨wb, wblk, hwin, hwb_bid, _, _, _, _, hwbm, hwsize_sz, hwh_le, hwn_le, _, hwh_imp⟩
    · refine ⟨by omega, by omega, by intro _; omega, Or.inl hwh0⟩
    · refine ⟨hwn_le, hwh_le, by intro hlt; by_cases hlt' : ctx.whave < ctx.wsize; exact absurd (hwh_imp hlt') (by omega); omega, ?_⟩
      by_cases hwh0 : ctx.whave = 0
      · exact Or.inl hwh0
      · refine Or.inr ⟨wb, 0, ?_, by simpa using hm.hrv_window.trans hwin, ?_⟩
        · simpa using hm.hwin_buf hbf wb hwb_bid (Nat.pos_of_ne_zero hwh0)
        · have := wblk.sizeLt; rw [ptrDiffLimit_val] at this; omega

def inffastDodistFBBlockAnn : List AnnStmt :=
  AnnStmt.ofCStmtList (inffastDodistFBTailStmts.take 4) ++
    [ .ifStmt (.binary .bitAnd (.var "op") (.lit 16 .i32 .none .dec none))
        (.block
          (AnnStmt.ofCStmtList
            [ .expr (.assign .eq (.var "dist") (.cast (.int .u32) (.paren (.arrow (.var "here") "val")))),
              .expr (.assign .andEq (.var "op") (.lit 15 .i32 .none .dec none)),
              .ifStmt (.binary .lt (.var "bits") (.var "op"))
                (.block [
                  .expr (.assign .addEq (.var "hold")
                    (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))),
                  .expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)),
                  inffastRefillFB1Stmt ])
                none,
              .expr (.assign .addEq (.var "dist")
                (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
                  (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))),
              .expr (.assign .shrEq (.var "hold") (.var "op")),
              .expr (.assign .subEq (.var "bits") (.var "op")),
              .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.binary .sub (.var "out") (.var "beg"))))) ] ++
            [inffastCopyWinFBAnn]))
        (some (AnnStmt.ofCStmt
          (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64 .i32 .none .dec none))) (.lit 0 .i32 .none .dec none))
            (.block [
              .expr (.assign .eq (.var "here")
                (.binary .add (.binary .add (.var "dcode") (.arrow (.var "here") "val"))
                  (.paren (.binary .bitAnd (.var "hold")
                    (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))))),
              .gotoStmt "dodist" ])
            (some (.block [
              .expr (.assign .eq (.arrow (.var "strm") "msg")
                (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance code"))),
              .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
              .breakStmt ]))))) ]

theorem inffastDodistFBBlockAnn_erase :
    AnnStmt.eraseList inffastDodistFBBlockAnn = inffastDodistFBTailStmts := rfl

def inffastDolenFBTailAnn : List AnnStmt :=
  AnnStmt.ofCStmtList (inffastDolenFBTailStmts.take 4) ++
    [ .ifStmt (.binary .eq (.var "op") (.lit 0 .i32 .none .dec none))
        (AnnStmt.ofCStmt (.block [
          .expr (.assign .eq
            (.deref (.incDec .postInc (.var "out")))
            (.cast (.int .u8) (.paren (.arrow (.var "here") "val")))) ]))
        (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 16 .i32 .none .dec none))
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
              inffastDodistFBBlockAnn))
          (some (AnnStmt.ofCStmt
            (.ifStmt (.binary .eq (.paren (.binary .bitAnd (.var "op") (.lit 64 .i32 .none .dec none))) (.lit 0 .i32 .none .dec none))
              (.block [
                .expr (.assign .eq (.var "here")
                  (.binary .add (.binary .add (.var "lcode") (.arrow (.var "here") "val"))
                    (.paren (.binary .bitAnd (.var "hold")
                      (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U .dec none) (.var "op"))) (.lit 1 .i32 .none .dec none))))))),
                .gotoStmt "dolen" ])
              (some (.ifStmt (.binary .bitAnd (.var "op") (.lit 32 .i32 .none .dec none))
                (.block [
                  .expr (.assign .eq (.arrow (.var "state") "mode") (.var "TYPE")),
                  .breakStmt ])
                (some (.block [
                  .expr (.assign .eq (.arrow (.var "strm") "msg")
                    (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid literal/length code"))),
                  .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
                  .breakStmt ]))))))))) ]

theorem inffastDolenFBTailAnn_erase :
    AnnStmt.eraseList inffastDolenFBTailAnn = inffastDolenFBTailStmts := rfl

def inffastLoopFBBodyAnn : AnnStmt :=
  .block
    (AnnStmt.ofCStmtList
      [ inffastRefillFB2Stmt,
        .expr (.assign .eq (.var "here")
          (.binary .add (.var "lcode") (.paren (.binary .bitAnd (.var "hold") (.var "lmask"))))),
        .labelStmt "dolen" .nop ] ++
      inffastDolenFBTailAnn)

theorem inffastLoopFBBodyAnn_erase :
    inffastLoopFBBodyAnn.erase = .block inffastLoopFBBodyStmts := rfl

theorem findGotoAnn_dolen_loopFB :
    AnnStmt.findGotoAnn "dolen" inffastLoopFBBodyAnn =
      some (.nop, [.stmts inffastDolenFBTailAnn, .blockEnd]) := rfl

theorem findGotoAnn_dodist_loopFB :
    AnnStmt.findGotoAnn "dodist" inffastLoopFBBodyAnn =
      some (.nop, [.stmts inffastDodistFBBlockAnn, .blockEnd, .blockEnd]) := rfl

def inffastLoopFBMeas (s : SymState) : Nat :=
  let lastOff := match s.regs.lookup "last" with | some (v, _) => ptrOffNat v | none => 0
  let inOff := match s.regs.lookup "in" with | some (v, _) => ptrOffNat v | none => 0
  let bits := match s.regs.lookup "bits" with | some (v, _) => u32ValNat v | none => 0
  8 * (lastOff + 5 - inOff) + bits

theorem inffastLoopFBMeas_eq {ctx : InffastCtx} {rv : InffastRegs}
    {m : Mem} {os : OSState} {inPos bits : Nat}
    (hin_le : inPos ≤ ctx.inCap) (hbits_lt : bits < 32)
    (hrv_in : rv.inPtr = .ptr ctx.ib (Int64.ofNat inPos))
    (hrv_last : rv.lastPtr = .ptr ctx.ib (Int64.ofNat (ctx.inCap - 5)))
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits)) :
    inffastLoopFBMeas ⟨rv.toEnv, [], m, os⟩ = 8 * (ctx.inCap - inPos) + bits := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hinCap_5 : 5 ≤ ctx.inCap := by have := ctx.hin0; have := ctx.hinCap; omega
  have hinCap_lt63 : ctx.inCap < 2 ^ 63 := by
    rcases ctx.hin0_buf with ⟨blk, _, _, _, _⟩; have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hlast_nat : ptrOffNat (.ptr ctx.ib (Int64.ofNat (ctx.inCap - 5))) = ctx.inCap - 5 := by
    simp only [ptrOffNat, int64_ofNat_toInt (by omega : ((ctx.inCap - 5 : Nat) : Int) < 2 ^ 63)]; rfl
  have hin_nat : ptrOffNat (.ptr ctx.ib (Int64.ofNat inPos)) = inPos := by
    simp only [ptrOffNat, int64_ofNat_toInt (by omega : (inPos : Int) < 2 ^ 63)]; rfl
  have hbits_nat : u32ValNat (.int .u32 (BitVec.ofNat IntKind.u32.bits bits)) = bits := by
    simp only [u32ValNat, BitVec.toNat_ofNat, hu32_bits]; exact Nat.mod_eq_of_lt (by omega)
  simp only [inffastLoopFBMeas, InffastRegs.lookup_last, hrv_last, InffastRegs.lookup_in, hrv_in,
    InffastRegs.lookup_bits, hrv_bits, hlast_nat, hin_nat, hbits_nat]
  omega

theorem inMutRanges_inffast_mono_outOff {sb ob stBid : BlockId} {soff outOff0 outOff1 : Int64}
    {outCap : Nat} (hle : outOff0.toInt.toNat ≤ outOff1.toInt.toNat) {x : BlockId} {i : Nat}
    (hx : InMutRanges (inffastMutRanges sb soff ob outOff1 outCap stBid) x i) :
    InMutRanges (inffastMutRanges sb soff ob outOff0 outCap stBid) x i := by
  rcases hx with ⟨r, hr, hrb, hlo, hhi⟩
  simp only [inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(sb, soff.toInt.toNat, soff.toInt.toNat + 12), by simp [inffastMutRanges], hrb, hlo, hhi⟩
  · exact ⟨(sb, soff.toInt.toNat + 24, soff.toInt.toNat + 36), by simp [inffastMutRanges], hrb, hlo, hhi⟩
  · exact ⟨(sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56), by simp [inffastMutRanges], hrb, hlo, hhi⟩
  · exact ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], hrb, Nat.le_trans hle hlo, hhi⟩
  · exact ⟨(stBid, 8, 12), by simp [inffastMutRanges], hrb, hlo, hhi⟩
  · exact ⟨(stBid, 96, 108), by simp [inffastMutRanges], hrb, hlo, hhi⟩

theorem touchesBlock_inffast_mono_outOff {sb ob stBid : BlockId} {soff outOff0 outOff1 : Int64}
    {outCap : Nat} {x : BlockId}
    (hx : TouchesBlock (inffastMutRanges sb soff ob outOff1 outCap stBid) x) :
    TouchesBlock (inffastMutRanges sb soff ob outOff0 outCap stBid) x := by
  rcases hx with ⟨r, hr, hrb⟩
  simp only [inffastMutRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(sb, soff.toInt.toNat, soff.toInt.toNat + 12), by simp [inffastMutRanges], hrb⟩
  · exact ⟨(sb, soff.toInt.toNat + 24, soff.toInt.toNat + 36), by simp [inffastMutRanges], hrb⟩
  · exact ⟨(sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56), by simp [inffastMutRanges], hrb⟩
  · exact ⟨(ob, outOff0.toInt.toNat, outCap), by simp [inffastMutRanges], hrb⟩
  · exact ⟨(stBid, 8, 12), by simp [inffastMutRanges], hrb⟩
  · exact ⟨(stBid, 96, 108), by simp [inffastMutRanges], hrb⟩

structure LoopFBBase (prog : Prog) (s0 : SymState) where
  ctx : InffastCtx
  init : InffastInitState ctx
  mEntry : Mem
  rv0 : InffastRegs
  inPos0 : Nat
  outPos0 : Nat
  bits0 : Nat
  hold0 : Nat
  strmVals0 : FieldVals
  stateVals0 : FieldVals
  madeProg0 : Bool
  hprog : ctx.prog = prog
  hm0 : InffastMut ctx rv0 mEntry ctx.osInit inPos0 outPos0 bits0 hold0 16200
    strmVals0 stateVals0 madeProg0 false
  hmut_ob0 : MemMutRange ctx.mInit mEntry ctx.ob ctx.outOff0.toInt.toNat ctx.outCap
  hs0_eq : s0 = { regs := rv0.toEnv, stack := [], mem := mEntry, os := ctx.osInit }
  hin0_le6 : inPos0 ≤ ctx.inCap - 6
  hout0_lt257 : outPos0 < ctx.outCap - 257

structure LoopEntryOK {prog : Prog} {s0 : SymState} (b : LoopFBBase prog s0)
    (m : Mem) (inPos outPos bits : Nat) (madeProgLoop isLive : Bool) : Prop where
  hm_next : b.mEntry.nextBlock ≤ m.nextBlock
  heff : LocalEffect b.mEntry m b.ctx.osInit b.ctx.osInit
    (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob (Int64.ofNat b.outPos0) b.ctx.outCap b.ctx.stBid)
    (fun _ => False) (fun _ => False) (fun _ => False)
  hin_ge : b.inPos0 ≤ inPos
  hout_ge : b.outPos0 ≤ outPos
  hconserve : 8 * (inPos : Int) - (bits : Int) ≥
    8 * (b.inPos0 : Int) - (b.bits0 : Int) + (if madeProgLoop then 1 else 0)
  hmut_e : isLive = true → MemMutRange b.mEntry m b.ctx.ob b.outPos0 b.ctx.outCap
  hsb_not_bad :
    readNatField? b.ctx.prog.tags m (.ptr b.ctx.stBid 0) "inflate_state" "mode" ≠ some 16209 →
      m.blocks b.ctx.sb = b.mEntry.blocks b.ctx.sb
  hsb_bad :
    readNatField? b.ctx.prog.tags m (.ptr b.ctx.stBid 0) "inflate_state" "mode" = some 16209 →
      ∀ mb, readField? b.ctx.prog.tags m (.ptr b.ctx.sb b.ctx.soff) "z_stream_s" "msg" = some (.ptr mb 0) →
        b.mEntry.nextBlock ≤ mb
  hob_e : outPos = b.outPos0 → m.blocks b.ctx.ob = b.mEntry.blocks b.ctx.ob

/-- G8 helper: a BAD-arm message fact yields the freshness bound on the stored `msg` block. -/
theorem msg_fresh_of_shape {tags : TypeEnv} {m X : Mem} {sb ob st : BlockId} {soff : Int64}
    {strmVals : FieldVals}
    (hstrm : StructAt tags m sb soff zStreamSchema true strmVals)
    (hmsg : ∃ msg bmsg, strmVals "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
      bmsg ≠ ob ∧ bmsg ≠ sb ∧ bmsg ≠ st ∧ CString m msg ∧
      ∃ blk, m.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ X.nextBlock ≤ bmsg) :
    ∀ mb, readField? tags m (.ptr sb soff) "z_stream_s" "msg" = some (.ptr mb 0) → X.nextBlock ≤ mb := by
  intro mb hrd
  obtain ⟨msg, bmsg, hmv, hmp, _, _, _, _, _, _, _, _, hfr⟩ := hmsg
  rw [structAt_readField?_eq hstrm rfl (by rfl) hmv, hmp] at hrd
  cases hrd; exact hfr

theorem LoopEntryOK.refl {prog : Prog} {s0 : SymState} (b : LoopFBBase prog s0) :
    LoopEntryOK b b.mEntry b.inPos0 b.outPos0 b.bits0 false true where
  hm_next := Nat.le_refl _
  heff := ⟨Nat.le_refl _, rfl, fun _ _ _ _ _ => rfl,
    fun _ blk hb _ _ => ⟨blk, hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩,
    fun _ h => False.elim h, fun _ _ hn hs => False.elim (by rw [hn] at hs; cases hs)⟩
  hin_ge := Nat.le_refl _
  hout_ge := Nat.le_refl _
  hconserve := by simp
  hmut_e := fun _ => MemMutRange.refl _ _ _ _
  hsb_not_bad := fun _ => rfl
  hsb_bad := fun h => by
    have hr := structAt_readNatField?_eq_u32 b.hm0.hstate rfl (by rfl) b.hm0.hstate_mode
    rw [hr] at h; exact absurd h (by decide)
  hob_e := fun _ => rfl

theorem LoopEntryOK.memMut_ob {prog : Prog} {s0 : SymState} {b : LoopFBBase prog s0}
    {m : Mem} {inPos outPos bits : Nat} {mp : Bool}
    (hent : LoopEntryOK b m inPos outPos bits mp true) :
    MemMutRange b.mEntry m b.ctx.ob b.outPos0 b.ctx.outCap :=
  hent.hmut_e rfl

theorem LoopEntryOK.with_in_bits {prog : Prog} {s0 : SymState} {b : LoopFBBase prog s0}
    {m : Mem} {inPos inPos' outPos bits bits' : Nat} {mp mp' isLive : Bool}
    (hent : LoopEntryOK b m inPos outPos bits mp isLive)
    (hin_le : inPos ≤ inPos')
    (hcons : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (b.inPos0 : Int) - (b.bits0 : Int) + (if mp' then 1 else 0)) :
    LoopEntryOK b m inPos' outPos bits' mp' isLive where
  hm_next := hent.hm_next
  heff := hent.heff
  hin_ge := Nat.le_trans hent.hin_ge hin_le
  hout_ge := hent.hout_ge
  hconserve := hcons
  hmut_e := hent.hmut_e
  hsb_not_bad := hent.hsb_not_bad
  hsb_bad := hent.hsb_bad
  hob_e := hent.hob_e

theorem LoopEntryOK.step_memMut {prog : Prog} {s0 : SymState} {b : LoopFBBase prog s0}
    {m m' : Mem} {inPos inPos' outPos outPos' bits bits' : Nat} {mp mp' : Bool}
    (hent : LoopEntryOK b m inPos outPos bits mp true)
    (hm : InffastMut b.ctx rv m b.ctx.osInit inPos outPos bits hold mode strmVals stateVals mp0 false)
    (hmut : MemMutRange m m' b.ctx.ob outPos outPos')
    (hin_le : inPos ≤ inPos') (hout_le : outPos ≤ outPos') (hout_cap : outPos' ≤ b.ctx.outCap)
    (hcons : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (b.inPos0 : Int) - (b.bits0 : Int) + (if mp' then 1 else 0)) :
    LoopEntryOK b m' inPos' outPos' bits' mp' true := by
  have h63 : b.outPos0 < 2 ^ 63 := by
    rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
  have hmut_w := hmut.widen hent.hout_ge hout_cap
  have hob_some : (m.blocks b.ctx.ob).isSome = true := by
    rcases hm.hout_buf with ⟨blk, hb, _⟩; simp [hb]
  have heff' := LocalEffect.step_memMutRange hent.heff hmut_w hob_some
    (⟨(b.ctx.ob, (Int64.ofNat b.outPos0).toInt.toNat, b.ctx.outCap), by simp [inffastMutRanges], rfl⟩)
    (fun i hi1 hi2 => by
      refine ⟨(b.ctx.ob, (Int64.ofNat b.outPos0).toInt.toNat, b.ctx.outCap), by simp [inffastMutRanges], rfl, ?_, hi2⟩
      rwa [int64_ofNat_toInt (by omega), Int.toNat_natCast])
  exact
    { hm_next := Nat.le_trans hent.hm_next hmut.1
      heff := heff'
      hin_ge := Nat.le_trans hent.hin_ge hin_le
      hout_ge := Nat.le_trans hent.hout_ge hout_le
      hconserve := hcons
      hmut_e := fun _ => (hent.hmut_e rfl).trans hmut_w
      hsb_not_bad := fun _ =>
        (hmut.2.1 b.ctx.sb b.ctx.hob_sb.symm).trans ((hent.hmut_e rfl).2.1 b.ctx.sb b.ctx.hob_sb.symm)
      hsb_bad := fun h mb hrd => hent.hsb_bad
        (by rwa [readNatField?_congr_block _ (hmut.2.1 b.ctx.stBid b.ctx.hob_st.symm)] at h) mb
        (by rwa [readField?_congr_block _ (hmut.2.1 b.ctx.sb b.ctx.hob_sb.symm)] at hrd)
      hob_e := fun h => by
        have := hent.hout_ge
        exact (MemMutRange.blocks_eq_of_empty hmut (by omega) hob_some).trans (hent.hob_e (by omega)) }

theorem LoopFBBase.liftEff {prog : Prog} {s0 : SymState} (b : LoopFBBase prog s0)
    {m' : Mem}
    (heff_e : LocalEffect b.mEntry m' b.ctx.osInit b.ctx.osInit
      (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob (Int64.ofNat b.outPos0) b.ctx.outCap b.ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False)) :
    LocalEffect b.ctx.mInit m' b.ctx.osInit b.ctx.osInit
      (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob b.ctx.outOff0 b.ctx.outCap b.ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  have h63 : b.outPos0 < 2 ^ 63 := by
    rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
  have heff_w : LocalEffect b.mEntry m' b.ctx.osInit b.ctx.osInit
      (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob b.ctx.outOff0 b.ctx.outCap b.ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have hle : b.ctx.outOff0.toInt.toNat ≤ (Int64.ofNat b.outPos0).toInt.toNat := by
      rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]; exact b.hm0.hout_bounds.1
    exact heff_e.mono
      (fun _ _ hx => inMutRanges_inffast_mono_outOff hle hx)
      (fun _ hx => touchesBlock_inffast_mono_outOff hx)
      (fun _ h => h) (fun _ h => h)
  exact localEffect_inffast_trans b.hm0.heff heff_w

theorem LoopEntryOK.of_eff {prog : Prog} {s0 : SymState} {b : LoopFBBase prog s0}
    {m' : Mem} {inPos inPos' outPos bits bits' : Nat} {mp mp' isLive : Bool}
    (hent : LoopEntryOK b m inPos outPos bits mp isLive)
    (hm_next' : b.mEntry.nextBlock ≤ m'.nextBlock)
    (heff' : LocalEffect b.mEntry m' b.ctx.osInit b.ctx.osInit
      (inffastMutRanges b.ctx.sb b.ctx.soff b.ctx.ob (Int64.ofNat b.outPos0) b.ctx.outCap b.ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hin_le : inPos ≤ inPos')
    (hcons : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (b.inPos0 : Int) - (b.bits0 : Int) + (if mp' then 1 else 0))
    (hsb_not_bad' :
      readNatField? b.ctx.prog.tags m' (.ptr b.ctx.stBid 0) "inflate_state" "mode" ≠ some 16209 →
        m'.blocks b.ctx.sb = b.mEntry.blocks b.ctx.sb)
    (hsb_bad' :
      readNatField? b.ctx.prog.tags m' (.ptr b.ctx.stBid 0) "inflate_state" "mode" = some 16209 →
        ∀ mb, readField? b.ctx.prog.tags m' (.ptr b.ctx.sb b.ctx.soff) "z_stream_s" "msg" = some (.ptr mb 0) →
          b.mEntry.nextBlock ≤ mb)
    (hob_e' : outPos = b.outPos0 → m'.blocks b.ctx.ob = b.mEntry.blocks b.ctx.ob) :
    LoopEntryOK b m' inPos' outPos bits' mp' false where
  hm_next := hm_next'
  heff := heff'
  hin_ge := Nat.le_trans hent.hin_ge hin_le
  hout_ge := hent.hout_ge
  hconserve := hcons
  hmut_e := fun h => by cases h
  hsb_not_bad := hsb_not_bad'
  hsb_bad := hsb_bad'
  hob_e := hob_e'

theorem InffastMut.rectx_of_entry
    {prog : Prog} {s0 : SymState} {ctx : InffastCtx} {b : LoopFBBase prog s0}
    {mEntry m' : Mem} {rv0 rv' : InffastRegs}
    {inPos0 outPos0 bits0 hold0 inPos' outPos' bits' hold' mode' : Nat}
    {strmVals0 stateVals0 strmVals' stateVals' : FieldVals} {madeProg0 isLive : Bool}
    (hprog : ctx.prog = prog)
    (hs0 : s0 = { regs := rv0.toEnv, stack := [], mem := mEntry, os := ctx.osInit })
    (hm0 : InffastMut ctx rv0 mEntry ctx.osInit inPos0 outPos0 bits0 hold0 16200
      strmVals0 stateVals0 madeProg0 false)
    (hent : LoopEntryOK b m' inPos' outPos' bits' true isLive)
    (hm' : InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' mode'
      strmVals' stateVals' true false) :
    InffastMut ctx rv' m' ctx.osInit inPos' outPos' bits' hold' mode'
      strmVals' stateVals' true false := by
  have hs_eq := hs0.symm.trans b.hs0_eq
  injection hs_eq with hregs_eq _ hmem_eq hos_eq
  have hrv0_eq : rv0 = b.rv0 := InffastRegs.toEnv_inj hregs_eq
  subst hrv0_eq
  have hsb_soff : b.ctx.sb = ctx.sb ∧ b.ctx.soff = ctx.soff := by
    have h := b.hm0.hrv_strm.symm.trans hm0.hrv_strm
    injection h with h1 h2; exact ⟨h1, h2⟩
  have hst : b.ctx.stBid = ctx.stBid := by
    have h := b.hm0.hrv_state.symm.trans hm0.hrv_state
    injection h
  have hob : b.ctx.ob = ctx.ob := by
    have h := b.hm0.hrv_out.symm.trans hm0.hrv_out
    injection h
  have hib : b.ctx.ib = ctx.ib := by
    have h := b.hm0.hrv_in.symm.trans hm0.hrv_in
    injection h
  have hbeg : b.ctx.begPos = ctx.begPos := by
    have h := b.hm0.hrv_beg.symm.trans hm0.hrv_beg
    injection h with _ hoff
    have h1 : b.ctx.begPos < 2 ^ 63 := by
      rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; have := b.ctx.begPos_le_outOff0; omega
    have h2 : ctx.begPos < 2 ^ 63 := by
      rcases hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := hm0.hout_bounds.2; have := ctx.begPos_le_outOff0; omega
    exact int64_ofNat_inj h1 h2 hoff
  have hinPos0 : b.inPos0 = inPos0 := by
    have h := b.hm0.hrv_in.symm.trans hm0.hrv_in
    injection h with _ hoff
    have h1 : b.inPos0 < 2 ^ 63 := by
      rcases b.hm0.hin_buf with ⟨blk, _, _, _, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hin_bounds.2; omega
    have h2 : inPos0 < 2 ^ 63 := by
      rcases hm0.hin_buf with ⟨blk, _, _, _, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := hm0.hin_bounds.2; omega
    exact int64_ofNat_inj h1 h2 hoff
  have houtPos0 : b.outPos0 = outPos0 := by
    have h := b.hm0.hrv_out.symm.trans hm0.hrv_out
    injection h with _ hoff
    have h1 : b.outPos0 < 2 ^ 63 := by
      rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
    have h2 : outPos0 < 2 ^ 63 := by
      rcases hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := hm0.hout_bounds.2; omega
    exact int64_ofNat_inj h1 h2 hoff
  have hbits0 : b.bits0 = bits0 := by
    have h := b.hm0.hrv_bits.symm.trans hm0.hrv_bits
    injection h with _ hbv
    have h1 : b.bits0 < 2 ^ 32 := by have := b.hm0.hbits_bound; simp only [Bool.false_eq_true, ↓reduceIte] at this; omega
    have h2 : bits0 < 2 ^ 32 := by have := hm0.hbits_bound; simp only [Bool.false_eq_true, ↓reduceIte] at this; omega
    exact bitVec32_ofNat_inj h1 h2 hbv
  have hinCap : b.ctx.inCap = ctx.inCap := by
    have h := b.hm0.hrv_last.symm.trans hm0.hrv_last
    injection h with _ hoff
    have h1 : b.ctx.inCap - 5 < 2 ^ 63 := by
      rcases b.hm0.hin_buf with ⟨blk, _, _, _, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have h2 : ctx.inCap - 5 < 2 ^ 63 := by
      rcases hm0.hin_buf with ⟨blk, _, _, _, _⟩
      have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
    have hsub := int64_ofNat_inj h1 h2 hoff
    have := b.ctx.hin0; have := b.ctx.hinCap; have := ctx.hin0; have := ctx.hinCap; omega
  have houtCap : b.ctx.outCap = ctx.outCap := by
    have h := b.hm0.hrv_end.symm.trans hm0.hrv_end
    injection h with _ hoff
    have h1 : b.ctx.outCap - 257 < 2 ^ 63 := by
      rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hsz) hlt
    have h2 : ctx.outCap - 257 < 2 ^ 63 := by
      rcases hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
      have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hsz) hlt
    have hsub := int64_ofNat_inj h1 h2 hoff
    have := b.ctx.hout0; have := b.ctx.outCap_eq; have := ctx.hout0; have := ctx.outCap_eq; omega
  have hstart : b.ctx.start = ctx.start := by
    have h := b.hm0.hrv_start.symm.trans hm0.hrv_start; injection h
  have hwsize : b.ctx.wsize = ctx.wsize := by
    have h := b.hm0.hrv_wsize.symm.trans hm0.hrv_wsize
    injection h with _ hbv; exact bitVec32_ofNat_inj b.ctx.hwsize_u32 ctx.hwsize_u32 hbv
  have hwhave : b.ctx.whave = ctx.whave := by
    have h := b.hm0.hrv_whave.symm.trans hm0.hrv_whave
    injection h with _ hbv; exact bitVec32_ofNat_inj b.ctx.hwhave_u32 ctx.hwhave_u32 hbv
  have hwnext : b.ctx.wnext = ctx.wnext := by
    have h := b.hm0.hrv_wnext.symm.trans hm0.hrv_wnext
    injection h with _ hbv; exact bitVec32_ofNat_inj b.ctx.hwnext_u32 ctx.hwnext_u32 hbv
  have hwinVal : b.ctx.winVal = ctx.winVal := b.hm0.hrv_window.symm.trans hm0.hrv_window
  have hback : b.ctx.back = ctx.back := by
    have h := b.hm0.hrv_back.symm.trans hm0.hrv_back
    injection h with _ hbv
    cases hb1 : b.ctx.back <;> cases hb2 : ctx.back <;> simp [hb1, hb2] at hbv ⊢
    · exact absurd hbv (by decide)
    · exact absurd hbv (by decide)
  have hlcode : b.ctx.lcodeVal = ctx.lcodeVal := b.hm0.hrv_lcode.symm.trans hm0.hrv_lcode
  have hdcode : b.ctx.dcodeVal = ctx.dcodeVal := b.hm0.hrv_dcode.symm.trans hm0.hrv_dcode
  have hlmask : b.ctx.lmask = ctx.lmask := by
    have h := b.hm0.hrv_lmask.symm.trans hm0.hrv_lmask; injection h
  have hdmask : b.ctx.distmask = ctx.distmask := by
    have h := b.hm0.hrv_dmask.symm.trans hm0.hrv_dmask; injection h
  have hprog_eq : b.ctx.prog = ctx.prog := b.hprog.trans hprog.symm
  have h63_out0 : b.outPos0 < 2 ^ 63 := by
    rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
  have heff_entry_ctx : LocalEffect mEntry m' ctx.osInit ctx.osInit
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have he := hmem_eq ▸ hos_eq ▸ hsb_soff.1 ▸ hsb_soff.2 ▸ hob ▸ houtCap ▸ hst ▸ hent.heff
    have hle : ctx.outOff0.toInt.toNat ≤ (Int64.ofNat b.outPos0).toInt.toNat := by
      rw [int64_ofNat_toInt (by omega), Int.toNat_natCast, houtPos0]; exact hm0.hout_bounds.1
    exact he.mono
      (fun _ _ hx => inMutRanges_inffast_mono_outOff hle hx)
      (fun _ hx => touchesBlock_inffast_mono_outOff hx)
      (fun _ h => h) (fun _ h => h)
  have heff_total : LocalEffect ctx.mInit m' ctx.osInit ctx.osInit
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) :=
    localEffect_inffast_trans hm0.heff heff_entry_ctx
  have hconserve_total : 8 * (inPos' : Int) - (bits' : Int) ≥
      8 * (ctx.inOff0.toInt : Int) - (ctx.bits0 : Int) + 1 := by
    have h1 := hm0.hconserve
    have h2 := hent.hconserve
    simp only [↓reduceIte] at h2
    rw [hinPos0, hbits0] at h2
    cases madeProg0 <;> simp at h1 <;> omega
  exact
    { hm_next := Nat.le_trans hm0.hm_next (hmem_eq ▸ hent.hm_next)
      hos := hos_eq ▸ hm'.hos
      heff := heff_total
      hin_bounds := ⟨by have := hm0.hin_bounds.1; have := hent.hin_ge; omega, hinCap ▸ hm'.hin_bounds.2⟩
      hout_bounds := ⟨by have := hm0.hout_bounds.1; have := hent.hout_ge; omega, houtCap ▸ hm'.hout_bounds.2⟩
      hbits_bound := hm'.hbits_bound
      hhold_bound := hm'.hhold_bound
      hconserve := hconserve_total
      hob_same := fun h => by
        have hge0 := hm0.hout_bounds.1
        have hge1 := hent.hout_ge
        have h1 := hent.hob_e (by omega)
        rw [hob] at h1
        rw [h1]
        have h2 := hm0.hob_same (by omega)
        first
          | (rw [← hmem_eq]; exact h2)
          | (rw [hmem_eq]; exact h2)
          | exact h2
      hmode := hm'.hmode
      hmsg_ok := ⟨fun hbad => by
        obtain ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, _⟩ := hm'.hmsg_ok.1 hbad
        have hm_rd := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
        rw [hbad] at hm_rd
        have hfr := hent.hsb_bad (by simpa using hm_rd) bmsg
          (by rw [structAt_readField?_eq hm'.hstrm rfl (by rfl) a1, a2])
        rw [← hsb_soff.1, ← hob, ← hst]
        exact ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9,
          Nat.le_trans hm0.hm_next (by first | (rw [hmem_eq]; exact hfr) | (rw [← hmem_eq]; exact hfr))⟩, fun hne => by
        have hm_rd := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
        have hm_lt : mode' < 2 ^ 32 := by rcases hm'.hmode with rfl | rfl | rfl <;> decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt] at hm_rd
        have hsb_eq : m'.blocks ctx.sb = mEntry.blocks ctx.sb := by
          have := hent.hsb_not_bad (by rw [hm_rd]; intro h1; exact hne (Option.some.inj h1))
          rwa [hsb_soff.1, ← hmem_eq] at this
        exact (readField?_blocks_eq_same hsb_eq).trans (hm0.hmsg_ok.2 (by decide))⟩
      hstrm := hprog_eq ▸ hsb_soff.1 ▸ hsb_soff.2 ▸ hm'.hstrm
      hstrm_state := hst ▸ hm'.hstrm_state
      hstate := hprog_eq ▸ hst ▸ hm'.hstate
      hstate_mode := hm'.hstate_mode
      hstate_sane := hm'.hstate_sane
      hin_buf := roByteBuf_of_localEffect_disjoint hm0.hin_buf heff_entry_ctx
        (not_touches_inffastMutRanges ctx.hib_sb ctx.hib_ob ctx.hib_st)
      hout_buf := hob ▸ hbeg ▸ houtCap ▸ hm'.hout_buf
      hback_win := hback ▸ hwhave ▸ hwsize ▸ hob ▸ hbeg ▸ hm'.hback_win
      hwin_buf := fun hbf wb hwb hwh => by
        refine roByteBuf_of_localEffect_disjoint (hm0.hwin_buf hbf wb hwb hwh) heff_entry_ctx ?_
        rcases ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb', hwb_st, hwb_ob, _, hwb_sb, _⟩
        · omega
        · rw [hwb] at hwb'; cases hwb'
          exact not_touches_inffastMutRanges hwb_sb hwb_ob hwb_st
      hrv_strm := hsb_soff.1 ▸ hsb_soff.2 ▸ hm'.hrv_strm
      hrv_start := hstart ▸ hm'.hrv_start
      hrv_state := hst ▸ hm'.hrv_state
      hrv_in := hib ▸ hm'.hrv_in
      hrv_last := hib ▸ hinCap ▸ hm'.hrv_last
      hrv_out := hob ▸ hm'.hrv_out
      hrv_beg := hob ▸ hbeg ▸ hm'.hrv_beg
      hrv_end := hob ▸ houtCap ▸ hm'.hrv_end
      hrv_wsize := hwsize ▸ hm'.hrv_wsize
      hrv_whave := hwhave ▸ hm'.hrv_whave
      hrv_wnext := hwnext ▸ hm'.hrv_wnext
      hrv_window := hwinVal ▸ hm'.hrv_window
      hrv_back := hback ▸ hm'.hrv_back
      hrv_hold := hm'.hrv_hold
      hrv_hold8 := fun h => by cases h
      hrv_bits := hm'.hrv_bits
      hrv_lcode := hlcode ▸ hm'.hrv_lcode
      hrv_dcode := hdcode ▸ hm'.hrv_dcode
      hrv_lmask := hlmask ▸ hm'.hrv_lmask
      hrv_dmask := hdmask ▸ hm'.hrv_dmask
      hrv_last8 := fun h => by cases h
      hrv_end8 := fun h => by cases h }

def LoopFBInv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : LoopFBBase prog s0) (rv : InffastRegs) (inPos outPos bits hold : Nat)
    (strmVals stateVals : FieldVals) (madeProg madeProgLoop : Bool),
    s = { regs := rv.toEnv, stack := [], mem := s.mem, os := b.ctx.osInit } ∧
    n = inffastLoopFBMeas s ∧
    InffastMut b.ctx rv s.mem s.os inPos outPos bits hold 16200 strmVals stateVals madeProg false ∧
    LoopEntryOK b s.mem inPos outPos bits madeProgLoop true ∧
    inPos ≤ b.ctx.inCap - 6 ∧ outPos < b.ctx.outCap - 257

def DolenFBInv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : LoopFBBase prog s0) (rv : InffastRegs) (inPos0_it inPos outPos bits hold idx : Nat)
    (hereOff : Int64) (strmVals stateVals : FieldVals) (madeProg madeProgLoop : Bool),
    s = { regs := rv.toEnv, stack := [], mem := s.mem, os := b.ctx.osInit } ∧
    n = inffastLoopFBMeas s ∧
    InffastMut b.ctx rv s.mem s.os inPos outPos bits hold 16200 strmVals stateVals madeProg false ∧
    LoopEntryOK b s.mem inPos outPos bits madeProgLoop true ∧
    inPos0_it ≤ b.ctx.inCap - 6 ∧ outPos < b.ctx.outCap - 257 ∧
    inPos0_it ≤ inPos ∧ inPos ≤ inPos0_it + 2 ∧
    (if idx < 2 ^ b.ctx.lenbits then 15 else 15 - b.ctx.lenbits) ≤ bits ∧
    8 * ((inPos - inPos0_it : Nat) : Int) - (bits : Int) ≤
      (if idx < 2 ^ b.ctx.lenbits then 0 else (b.ctx.lenbits : Int)) ∧
    idx < b.ctx.lcnt ∧ hereOff.toInt = b.ctx.lcOff.toInt + (idx * 4 : Nat) ∧
    rv.here = .ptr b.ctx.lcBid hereOff

def DodistFBInv (prog : Prog) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  ∃ (b : LoopFBBase prog s0) (rv : InffastRegs) (inPos0_it inPos outPos bits hold len idx : Nat)
    (hereOff : Int64) (strmVals stateVals : FieldVals),
    s = { regs := rv.toEnv, stack := [], mem := s.mem, os := b.ctx.osInit } ∧
    n = inffastLoopFBMeas s ∧
    InffastMut b.ctx rv s.mem s.os inPos outPos bits hold 16200 strmVals stateVals true false ∧
    LoopEntryOK b s.mem inPos outPos bits true true ∧
    inPos0_it ≤ b.ctx.inCap - 6 ∧ outPos < b.ctx.outCap - 257 ∧
    inPos0_it ≤ inPos ∧ inPos ≤ inPos0_it + 5 ∧
    3 ≤ len ∧ len ≤ 258 ∧ rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len) ∧
    (if idx < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits ∧
    8 * ((inPos - inPos0_it : Nat) : Int) - (bits : Int) ≤
      (if idx < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) ∧
    idx < b.ctx.dcnt ∧ hereOff.toInt = b.ctx.dcOff.toInt + (idx * 4 : Nat) ∧
    rv.here = .ptr b.ctx.dcBid hereOff

def LoopFBDone (prog : Prog) (s0 : SymState) (s : SymState) : Prop :=
  ∃ (b : LoopFBBase prog s0) (rv : InffastRegs) (inPos outPos bits hold mode : Nat)
    (strmVals stateVals : FieldVals) (isLive : Bool),
    s = { regs := rv.toEnv, stack := [], mem := s.mem, os := b.ctx.osInit } ∧
    InffastMut b.ctx rv s.mem s.os inPos outPos bits hold mode strmVals stateVals true false ∧
    LoopEntryOK b s.mem inPos outPos bits true isLive

def inffastLoopFBAnn (prog : Prog) : AnnStmt :=
  .doWhileGotos inffastLoopFBBodyAnn inffastLoopFBCond
    (LoopFBInv prog) [("dolen", DolenFBInv prog), ("dodist", DodistFBInv prog)]
    inffastLoopFBMeas

theorem inffastLoopFBAnn_erase (prog : Prog) :
    (inffastLoopFBAnn prog).erase = inffastLoopFBStmt := by
  rw [inffastLoopFBStmt_eq]
  simp only [inffastLoopFBAnn, AnnStmt.erase, inffastLoopFBBodyAnn_erase]
  rfl

theorem inffast_conserve_shift (a c : Nat) :
    8 * ((a + 1 : Nat) : Int) - ((c + 8 : Nat) : Int) = 8 * (a : Int) - (c : Int) := by
  omega

theorem inffast_meas_drop {inCap inPos inPos2 bits bits' bits2 bits3 bitsv op_e : Nat}
    (hb_sub : bits' = bits - bitsv) (hsub_ok : bitsv ≤ bits) (hbitsv : 1 ≤ bitsv)
    (hb3 : bits3 = bits2 - op_e) (hop_le : op_e ≤ bits2)
    (hin1 : inPos ≤ inCap) (hin2 : inPos2 ≤ inCap)
    (h8 : 8 * (inPos2 : Int) - (bits2 : Int) = 8 * (inPos : Int) - (bits' : Int)) :
    8 * (inCap - inPos2) + bits3 < 8 * (inCap - inPos) + bits := by
  omega

theorem inffast_dodist_fb_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g) (userExt : ExtHandler)
    {retTy : CTy} {k_dist : ContPost} {s0 : SymState}
    (b : LoopFBBase prog s0)
    {m : Mem} {rv : InffastRegs}
    {inPos0_it inPos outPos bits hold len idx : Nat} {hereOff : Int64}
    {strmVals stateVals : FieldVals}
    (hm : InffastMut b.ctx rv m b.ctx.osInit inPos outPos bits hold 16200 strmVals stateVals true false)
    (hent : LoopEntryOK b m inPos outPos bits true true)
    (hin0_le6 : inPos0_it ≤ b.ctx.inCap - 6)
    (hout_lt257 : outPos < b.ctx.outCap - 257)
    (hin_ge_it : inPos0_it ≤ inPos) (hin_le_it : inPos ≤ inPos0_it + 5)
    (hlen_ge : 3 ≤ len) (hlen_le : len ≤ 258)
    (hbits_ge : (if idx < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits)
    (hpot : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits : Int) ≤
      (if idx < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)))
    (hidx_lt : idx < b.ctx.dcnt)
    (hhereOff : hereOff.toInt = b.ctx.dcOff.toInt + (idx * 4 : Nat))
    (hrv_here : rv.here = .ptr b.ctx.dcBid hereOff)
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len))
    (hk_norm : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' outPos' bits' hold' : Nat),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos' bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m' inPos' outPos' bits' true true →
      inPos ≤ inPos' → inPos' ≤ inPos0_it + 6 →
      outPos ≤ outPos' → outPos' ≤ outPos + len →
      8 * (b.ctx.inCap - inPos') + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_dist.normal { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_brk : ∀ (m' : Mem) (rv' : InffastRegs) (inPos' bits' hold' : Nat)
      (strmVals' stateVals' : FieldVals) (isLive : Bool),
      InffastMut b.ctx rv' m' b.ctx.osInit inPos' outPos bits' hold' 16209
        strmVals' stateVals' true false →
      LoopEntryOK b m' inPos' outPos bits' true isLive →
      k_dist.onBreak { regs := rv'.toEnv, stack := [], mem := m', os := b.ctx.osInit })
    (hk_goto : ∀ (rv' : InffastRegs) (bits' hold' idx' : Nat) (hereOff' : Int64),
      InffastMut b.ctx rv' m b.ctx.osInit inPos outPos bits' hold' 16200
        strmVals stateVals true false →
      LoopEntryOK b m inPos outPos bits' true true →
      (if idx' < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits' →
      8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤
        (if idx' < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) →
      idx' < b.ctx.dcnt →
      hereOff'.toInt = b.ctx.dcOff.toInt + (idx' * 4 : Nat) →
      rv'.here = .ptr b.ctx.dcBid hereOff' →
      rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits len) →
      8 * (b.ctx.inCap - inPos) + bits' < 8 * (b.ctx.inCap - inPos) + bits →
      k_dist.onGoto "dodist" { regs := rv'.toEnv, stack := [], mem := m, os := b.ctx.osInit }) :
    vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts prog.globalEnv
      retTy k_dist { regs := rv.toEnv, stack := [], mem := m, os := b.ctx.osInit }
      inffastDodistFBBlockAnn := by
  have htags : prog.tags = (progOfTUs Zlib.allFiles).tags := b.hprog ▸ b.ctx.htags
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hu16_bits : IntKind.u16.bits = 16 := rfl
  have hu64_bits : IntKind.u64.bits = 64 := rfl
  have hbits_lt32 : bits < 32 := by have := hm.hbits_bound; simpa using this
  have hhold_lt : hold < 2 ^ 64 := hm.hhold_bound
  have hin_le_cap : inPos ≤ b.ctx.inCap := hm.hin_bounds.2
  have hout_bounds := hm.hout_bounds
  have hcb : CursorBuf m b.ctx.ob b.ctx.begPos outPos b.ctx.outCap := hm.hout_buf
  have hmut_ob_e : MemMutRange b.mEntry m b.ctx.ob b.outPos0 b.ctx.outCap := hent.memMut_ob
  have hmut_ob0 : MemMutRange b.ctx.mInit m b.ctx.ob b.ctx.outOff0.toInt.toNat b.ctx.outCap :=
    b.hmut_ob0.trans (hmut_ob_e.widen b.hm0.hout_bounds.1 (Nat.le_refl _))
  have hdc_ptr : CodeTableValid prog.tags m (.ptr b.ctx.dcBid b.ctx.dcOff) b.ctx.distbits b.ctx.dcnt true := by
    have hdc0 : CodeTableValid prog.tags b.ctx.mInit b.ctx.dcodeVal b.ctx.distbits b.ctx.dcnt true := by
      have h0 := b.ctx.hdc; rwa [b.hprog] at h0
    rw [b.ctx.hdcodeVal] at hdc0
    exact codeTableValid_of_memMut_ne hdc0 rfl b.ctx.hdc_ne_ob hmut_ob0
  obtain ⟨opv, bitsv, valv, hopv_lt, hbitsv_lt, hvalv_lt, hslot, hst_here⟩ :=
    hdc_ptr.elemStructAt htags hidx_lt
  have hhere_eq : hereOff = Int64.ofInt (b.ctx.dcOff.toInt + (idx * 4 : Nat)) :=
    hereOff_eq_of_toInt hdc_ptr hidx_lt hhereOff
  have hst_here' : StructAt prog.tags m b.ctx.dcBid hereOff codeCTySchema false
      (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat IntKind.u8.bits opv))).set
        "bits" (.int .u8 (BitVec.ofNat IntKind.u8.bits bitsv))).set
        "val" (.int .u16 (BitVec.ofNat IntKind.u16.bits valv))) :=
    hhere_eq ▸ hst_here
  obtain ⟨hbitsv_ge, hbitsv_le, hbitsv_root, hslot_cases⟩ := codeSlotEntry_dist_props hslot
  have hdb_le : b.ctx.distbits ≤ 15 := b.ctx.hdbits.2.1
  have hbits_sub_ok : bitsv ≤ bits := by
    by_cases hr : idx < 2 ^ b.ctx.distbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hbits_ge; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hbits_ge; omega
  dsimp only [inffastDodistFBBlockAnn, List.take, AnnStmt.ofCStmtList, AnnStmt.ofCStmt,
    AnnStmt.ofCStmtWithStack, AnnStmt.ofCStmtListWithStack, List.map, List.cons_append, List.nil_append]
  refine inffast_consume_here_bits_fb_vc htags hbitsv_ge hbitsv_le hbits_sub_ok (by omega)
    hopv_lt hvalv_lt hrv_here (hm.hrv_hold rfl) hm.hrv_bits hst_here' ?_
  intro hold' bits' hhold'_lt hbits'_eq
  have hpot' : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤ 35 := by
    by_cases hr : idx < 2 ^ b.ctx.distbits
    · simp only [hr, ↓reduceIte] at hbitsv_root hpot; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_false] at hbitsv_root hpot; omega
  have hbits'_lt32 : bits' < 32 := by omega
  -- `if (op & 16) ... else if ((op & 64) == 0) ... else ...`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; vc_unfold
  have hopv_u32_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have h16_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16).toInt).toNat = 16 := rfl
  have h64_u32 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat = 64 := rfl
  let rv_c : InffastRegs :=
    { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits opv) }
        with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold') }
        with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }
  have hconserve_c : 8 * (inPos : Int) - (bits' : Int) ≥
      8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
    have := hm.hconserve; simp only [↓reduceIte] at this; omega
  have hm_c : InffastMut b.ctx rv_c m b.ctx.osInit inPos outPos bits' hold' 16200
      strmVals stateVals true false :=
    { hm with
      hbits_bound := by simpa using hbits'_lt32
      hhold_bound := hhold'_lt
      hconserve := hconserve_c
      hrv_hold := fun _ => rfl
      hrv_hold8 := fun h => by cases h
      hrv_bits := rfl }
  rcases hslot_cases with
      ⟨h16_ne, hextra_le, _, hval_ge1, hval_bound⟩ |
      ⟨h16_eq, h64_eq, hisRoot, hopv_ge1, hbitsv_eq_root, hop_plus_root, h2r_le_val, hsub_cnt⟩ |
      ⟨h16_eq, h64_ne⟩
  · -- Case 1: `op & 16 != 0`
    constructor
    · intro _; rw [vcStmtGen_block_cons_mk]
      -- `[0]` `dist = (unsigned)(here->val);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
      rw [InffastRegs.lookup_dist]; vc_unfold_to_loop
      refine vcExprR_here_val (rv := rv_c) htags hrv_here hst_here' ?_
      vc_unfold
      rw [InffastRegs.lookup_dist]; vc_unfold
      have hvalv_u32 : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u16.bits valv).toNat : Int) =
          BitVec.ofNat IntKind.u32.bits valv := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, hu16_bits, hu32_bits]
        rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hvalv_u32]
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      rw [InffastRegs.set_dist]
      -- `[1]` `op &= 15;`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_op, show rv_c.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv) from rfl]
      vc_unfold
      rw [InffastRegs.lookup_op, show rv_c.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv) from rfl]
      vc_unfold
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
      -- `[2]` `if (bits < op) { hold += *in++ << bits; bits += 8; if (bits < op) ... }`
      let op_e := opv &&& 15
      have hop_e_nat : (BitVec.ofNat IntKind.u32.bits op_e).toNat = op_e := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      have hbits'_nat : (BitVec.ofNat IntKind.u32.bits bits').toNat = bits' := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      rw [InffastRegs.lookup_bits,
        show rv_c.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits') from rfl]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      let afterDistRefill :
          ∀ inPos2 bits2 hold2,
            inPos ≤ inPos2 → inPos2 ≤ inPos0_it + 6 →
            op_e ≤ bits2 → bits2 < 32 → hold2 < 2 ^ 64 →
            8 * (inPos2 : Int) - (bits2 : Int) ≥
              8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 →
            8 * (inPos2 : Int) - (bits2 : Int) ≥
              8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 →
            8 * (inPos2 : Int) - (bits2 : Int) = 8 * (inPos : Int) - (bits' : Int) →
            vcStmtListGen true prog zlibPointerConfig (inffastCallSpecs h userExt).toContracts
              prog.globalEnv retTy
              { k_dist with
                normal := fun s' => k_dist.normal (s'.exitBlock rv.toEnv.length 0)
                onBreak := fun s' => k_dist.onBreak (s'.exitBlock rv.toEnv.length 0)
                onContinue := fun s' => k_dist.onContinue (s'.exitBlock rv.toEnv.length 0)
                onGoto := fun lbl s' => k_dist.onGoto lbl (s'.exitBlock rv.toEnv.length 0) }
              { regs := { { { { { rv_c with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits valv) }
                  with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op_e) }
                  with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
                  with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold2) }
                  with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits2) }.toEnv,
                stack := [], mem := m, os := b.ctx.osInit }
              (AnnStmt.ofCStmtList
                [ .expr (.assign .addEq (.var "dist")
                    (.binary .bitAnd (.cast (.int .u32) (.var "hold"))
                      (.paren (.binary .sub (.paren (.binary .shl (.lit 1 .u32 .U) (.var "op"))) (.lit 1))))),
                  .expr (.assign .shrEq (.var "hold") (.var "op")),
                  .expr (.assign .subEq (.var "bits") (.var "op")),
                  .expr (.assign .eq (.var "op") (.cast (.int .u32) (.paren (.binary .sub (.var "out") (.var "beg"))))) ] ++
                [inffastCopyWinFBAnn]) := by
        intro inPos2 bits2 hold2 hin2_ge hin2_le hop_le_b2 hb2_lt32 hhold2_lt hcons2 hcons2_e h8_eq
        dsimp only [AnnStmt.ofCStmtList, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
          AnnStmt.ofCStmtListWithStack, List.map, List.cons_append, List.nil_append]
        -- `dist += (unsigned)hold & ((1U << op) - 1);`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
        rw [InffastRegs.lookup_dist]; vc_unfold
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
        let extra := hold2 % 2 ^ op_e
        have hextra_nat : (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold2).toNat : Int) &&&
            (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)).toNat = extra :=
          bv_u32_cast_u64_bitAnd_shl1_sub1_eq (hold8 := hold2) (k := op_e) (by omega)
        have hextra_lt : extra < 2 ^ op_e := Nat.mod_lt _ (Nat.pow_pos (by decide))
        let distv := valv + extra
        have hdistv_ge : 1 ≤ distv := by omega
        have hdistv_le : distv ≤ 32768 := by
          dsimp only [distv, op_e] at *
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hval_bound
          omega
        have hdist_add : BitVec.ofNat IntKind.u32.bits valv +
            (BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u64.bits hold2).toNat : Int) &&&
              (BitVec.ofNat IntKind.u32.bits (1 <<< op_e) - BitVec.ofInt IntKind.u32.bits 1)) =
            BitVec.ofNat IntKind.u32.bits distv := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hextra_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hu32_bits,
            Nat.mod_eq_of_lt (by omega : valv < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : distv < 2 ^ 32)]
        rw [InffastRegs.lookup_dist]; vc_unfold
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl, hdist_add]; vc_unfold
        refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_dist]
        -- `hold >>= op;`
        rw [InffastRegs.lookup_hold]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        rw [InffastRegs.lookup_hold]; vc_unfold
        rw [hop_e_nat]; simp only [Int.toNat_natCast]
        let hold3 := (BitVec.ofNat IntKind.u64.bits hold2 >>> op_e).toNat
        have hhold3_lt : hold3 < 2 ^ 64 := BitVec.isLt _
        have hhold3_bv : (BitVec.ofNat IntKind.u64.bits hold2 >>> op_e) =
            BitVec.ofNat IntKind.u64.bits hold3 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hu64_bits, Nat.mod_eq_of_lt hhold3_lt]; rfl
        rw [hhold3_bv]
        refine ⟨⟨by omega, by omega⟩, ⟨_, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_hold]
        -- `bits -= op;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
        rw [InffastRegs.lookup_bits]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        rw [InffastRegs.lookup_bits]; vc_unfold
        let bits3 := bits2 - op_e
        have hbits3_lt32 : bits3 < 32 := by omega
        have hbits3_sub : BitVec.ofNat IntKind.u32.bits bits2 - BitVec.ofNat IntKind.u32.bits op_e =
            BitVec.ofNat IntKind.u32.bits bits3 := by
          have hrhs : (BitVec.ofNat IntKind.u32.bits bits3).toNat = bits3 := by
            rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
          have hb2_nat : (BitVec.ofNat IntKind.u32.bits bits2).toNat = bits2 := by
            rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, hb2_nat, hop_e_nat, hrhs, hu32_bits,
            show 2 ^ 32 - op_e + bits2 = 2 ^ 32 + bits3 by dsimp [bits3]; omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hbits3_sub]
        refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_bits]
        -- `op = (unsigned)(out - beg);`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        rw [InffastRegs.lookup_out, hm.hrv_out]; vc_unfold
        rw [InffastRegs.lookup_beg, hm.hrv_beg]; vc_unfold
        have houtCap_lt63 : b.ctx.outCap < 2 ^ 63 := by
          rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
        have hbeg_le_out : b.ctx.begPos ≤ outPos := by
          have := b.ctx.begPos_le_outOff0; have := hout_bounds.1; omega
        have hdiff_u32 : outPos - b.ctx.begPos < 2 ^ 32 := by
          have := b.ctx.houtCap; have := b.ctx.hstart_u32; omega
        have hop_diff := hcb.evalPtrDiff (cfg := zlibPointerConfig) (tags := prog.tags)
          (el := .int .u8) (p1 := outPos) (p2 := b.ctx.begPos)
          (int64_ofNat_toInt (by omega))
          (int64_ofNat_toInt (by omega))
          (by omega) (by have := b.ctx.houtCap; omega) rfl
        rw [vcBinary_ptr_ptr_sub]
        simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte]
        rw [hop_diff]
        dsimp only [Option.map_some]
        vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        have hop_u32_diff : BitVec.ofInt IntKind.u32.bits
            (BitVec.ofInt IntKind.i64.bits (↑outPos - ↑b.ctx.begPos)).toInt =
            BitVec.ofNat IntKind.u32.bits (outPos - b.ctx.begPos) := by
          apply BitVec.eq_of_toNat_eq
          have hdiff_64 : (BitVec.ofInt IntKind.i64.bits ((outPos : Int) - (b.ctx.begPos : Int))).toInt =
              (outPos : Int) - (b.ctx.begPos : Int) :=
            int64_ofInt_toInt (by omega) (by omega)
          rw [hdiff_64, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32_bits,
            Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt hdiff_u32]
          omega
        rw [hop_u32_diff]
        refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_op]
        -- `inffastCopyWinFBAnn`
        rw [vcStmtListGen_singleton_mk]
        let rv_w : InffastRegs :=
          { { { { { { { rv_c with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits distv) }
                with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
                with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold3) }
                with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits3) }
                with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.ctx.begPos)) }
                with outPtr := rv.outPtr }
            with len := rv.len }
        have h_inCap6 : 6 ≤ b.ctx.inCap := by
          have := b.ctx.hin0; have := b.ctx.hinCap; omega
        have hconserve3 : 8 * (inPos2 : Int) - (bits3 : Int) ≥
            8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by omega
        have hm_w : InffastMut b.ctx rv_w m b.ctx.osInit inPos2 outPos bits3 hold3 16200
            strmVals stateVals true false :=
          { hm_c with
            hin_bounds := ⟨by have := hm.hin_bounds.1; omega, by omega⟩
            hbits_bound := by simpa using hbits3_lt32
            hhold_bound := hhold3_lt
            hconserve := hconserve3
            hrv_in := rfl
            hrv_hold := fun _ => rfl
            hrv_hold8 := fun h => by cases h
            hrv_bits := rfl }
        obtain ⟨hwn_le, hwh_le, hwh_imp, hwin_case⟩ := hm_w.copy_win_args
        have hob_e_some : (b.mEntry.blocks b.ctx.ob).isSome = true := by
          rcases b.hm0.hout_buf with ⟨blk, hb, _⟩; simp [hb]
        have h63_out0_e : b.outPos0 < 2 ^ 63 := by
          rcases b.hm0.hout_buf with ⟨blk, _, _, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; have := b.hm0.hout_bounds.2; omega
        have hout0_e_nat : (Int64.ofNat b.outPos0).toInt.toNat = b.outPos0 := by
          rw [int64_ofNat_toInt (by omega), Int.toNat_natCast]
        have hmut_ob_e' : MemMutRange b.mEntry m b.ctx.ob (Int64.ofNat b.outPos0).toInt.toNat b.ctx.outCap := by
          rwa [hout0_e_nat]
        have hent_w : LoopEntryOK b m inPos2 outPos bits3 true true := by
          have := hent.hconserve; simp only [↓reduceIte] at this
          have hb3_le : bits3 ≤ bits2 := Nat.sub_le _ _
          exact hent.with_in_bits hin2_ge (by simp only [↓reduceIte]; omega)
        dsimp only
        have h257 : 257 ≤ b.ctx.outCap :=
          Nat.le_of_not_lt fun h => by
            rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)] at hout_lt257
            cases hout_lt257
        have hout_258 : outPos + 258 ≤ b.ctx.outCap := by
          rw [← Nat.add_assoc outPos 1 257]
          exact Nat.add_le_of_le_sub h257 (Nat.succ_le_of_lt hout_lt257)
        have hout_fit_e : outPos + len ≤ b.ctx.outCap :=
          Nat.le_trans (Nat.add_le_add_left hlen_le outPos) hout_258
        rw [← hm.hrv_out, ← hm.hrv_beg]
        refine inflate_fast_copy_window_fb_vc h
          (rv := { { { { { rv_c with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits distv) }
                with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
                with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold3) }
                with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits3) }
                with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (outPos - b.ctx.begPos)) } )
          (m0 := b.mEntry) (os := b.ctx.osInit) (outOff0 := Int64.ofNat b.outPos0)
          hent.hm_next b.hm0.hstrm.lt_nextBlock b.hm0.hout_buf.lt_nextBlock b.hm0.hstate.lt_nextBlock
          b.ctx.hsb_st b.ctx.hob_sb.symm b.ctx.hob_st.symm hob_e_some hmut_ob_e' hcb
          b.ctx.hwsize_u32 b.ctx.hwsize_le hwn_le hwh_le hwh_imp rfl hdiff_u32
          hlen_ge hlen_le hdistv_ge hdistv_le hout_fit_e hwin_case
          (by have h0 := b.hm0.hstrm; rwa [b.hprog] at h0) b.hm0.hstrm_state
          (by have h0 := b.hm0.hstate; rwa [b.hprog] at h0) b.hm0.hstate_sane
          hm.hrv_strm hm.hrv_state hm.hrv_out hm.hrv_wsize hm.hrv_wnext hm.hrv_whave
          rfl hrv_len rfl ?_ ?_
        · intro m' op' len' from' hcb' hmut'
          dsimp only
          rw [show List.length _ = 27 from rfl,
              exitBlock_inffastRegs _ 27 0 rfl rfl]
          let rv' : InffastRegs :=
            { { { { { { { { rv_c with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits distv) }
                  with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
                  with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold3) }
                  with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits3) }
                  with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
                  with fromPtr := from' }
                  with outPtr := .ptr b.ctx.ob (Int64.ofNat (outPos + len)) }
          have hm' := hm_w.step_fb hmut' hcb' (Nat.le_refl _) hm_w.hin_bounds.2
            (Nat.le_add_right _ _) hout_fit_e hbits3_lt32 hhold3_lt (madeProg' := true) hconserve3
            hm.hrv_strm hm.hrv_start hm.hrv_state rfl hm.hrv_last rfl hm.hrv_beg hm.hrv_end
            hm.hrv_wsize hm.hrv_whave hm.hrv_wnext hm.hrv_window hm.hrv_back rfl rfl
            hm.hrv_lcode hm.hrv_dcode hm.hrv_lmask hm.hrv_dmask
            (rv' := rv')
          have hent' : LoopEntryOK b m' inPos2 (outPos + len) bits3 true true :=
            hent_w.step_memMut hm_w hmut' (Nat.le_refl _) (Nat.le_add_right _ _) hout_fit_e
              hent_w.hconserve
          have hmeas' : 8 * (b.ctx.inCap - inPos2) + bits3 < 8 * (b.ctx.inCap - inPos) + bits :=
            inffast_meas_drop hbits'_eq hbits_sub_ok hbitsv_ge rfl hop_le_b2
              hin_le_cap hm_w.hin_bounds.2 h8_eq
          exact hk_norm m' rv' inPos2 (outPos + len) bits3 hold3 hm' hent' hin2_ge hin2_le
            (Nat.le_add_right _ _) (Nat.le_refl _) hmeas'
        · intro m' strmVals' stateVals' hm_next' heff_e' hstrm' hstrm_st' hstate' hmode' hsane'
            hmsg' hcb' hpres'
          dsimp only
          rw [show List.length _ = 27 from rfl,
              exitBlock_inffastRegs _ 27 0 rfl rfl]
          let rv' : InffastRegs :=
            { { { { { rv_c with dist := .int .u32 (BitVec.ofNat IntKind.u32.bits distv) }
                with inPtr := .ptr b.ctx.ib (Int64.ofNat inPos2) }
                with hold := .int .u64 (BitVec.ofNat IntKind.u64.bits hold3) }
                with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits3) }
                with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (distv - (outPos - b.ctx.begPos))) }
          have heff' := b.liftEff heff_e'
          have hp_tags : b.ctx.prog.tags = prog.tags := congrArg Prog.tags b.hprog
          have hob_some_m : (m.blocks b.ctx.ob).isSome = true := by
            rcases hcb with ⟨blk, hb, _⟩; simp [hb]
          have hob_eq_m : m'.blocks b.ctx.ob = m.blocks b.ctx.ob :=
            hpres' b.ctx.ob b.ctx.hob_sb b.ctx.hob_st hob_some_m
          have hm' : InffastMut b.ctx rv' m' b.ctx.osInit inPos2 outPos bits3 hold3 16209
              strmVals' stateVals' true false :=
            { hm_next := Nat.le_trans b.hm0.hm_next hm_next'
              hos := rfl
              heff := heff'
              hob_same := fun h => hob_eq_m.trans (hm.hob_same h)
              hin_bounds := ⟨Nat.le_trans hm.hin_bounds.1 hin2_ge,
                Nat.le_trans hin2_le (Nat.add_le_of_le_sub h_inCap6 hin0_le6)⟩
              hout_bounds := hm.hout_bounds
              hbits_bound := by simpa using hbits3_lt32
              hhold_bound := hhold3_lt
              hconserve := hconserve3
              hmode := Or.inr (Or.inr rfl)
              hmsg_ok := ⟨fun _ => by
                obtain ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, a10⟩ := hmsg'
                exact ⟨msg, bmsg, a1, a2, a3, a4, a5, a6, blk, a7, a8, a9, Nat.le_trans b.hm0.hm_next a10⟩,
                fun hne => False.elim (hne rfl)⟩
              hstrm := by rw [hp_tags]; exact hstrm'
              hstrm_state := hstrm_st'
              hstate := by rw [hp_tags]; exact hstate'
              hstate_mode := hmode'
              hstate_sane := hsane'
              hin_buf := roByteBuf_of_localEffect_disjoint b.ctx.hin0_buf heff'
                (not_touches_inffastMutRanges b.ctx.hib_sb b.ctx.hib_ob b.ctx.hib_st)
              hout_buf := hcb'
              hback_win := fun hbt hwh => ROByteBuf.blocks_eq (hm.hback_win hbt hwh) hob_eq_m
              hwin_buf := fun hbf wb hwb hwh => by
                refine roByteBuf_of_localEffect_disjoint (b.hm0.hwin_buf hbf wb hwb hwh) heff_e' ?_
                rcases b.ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb', _, _, hwb', hwb_st, hwb_ob, _, hwb_sb, _⟩
                · omega
                · rw [hwb] at hwb'; cases hwb'
                  exact not_touches_inffastMutRanges hwb_sb hwb_ob hwb_st
              hrv_strm := hm.hrv_strm
              hrv_start := hm.hrv_start
              hrv_state := hm.hrv_state
              hrv_in := rfl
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
          have hent' := hent_w.of_eff hm_next' heff_e' (Nat.le_refl _) hent_w.hconserve
            (by intro hne; exfalso; apply hne
                have hr := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
                simpa using hr)
            (fun _ => msg_fresh_of_shape hm'.hstrm hmsg')
            (fun h => hob_eq_m.trans (hent_w.hob_e h))
          exact hk_brk m' rv' inPos2 bits3 hold3 strmVals' stateVals' false hm' hent'
      by_cases hlt_op : bits' < op_e
      · have hlt_i : ((BitVec.ofNat IntKind.u32.bits bits').toNat : Int) <
            (BitVec.ofNat IntKind.u32.bits (opv &&& 15)).toNat := by
          dsimp only [op_e] at *; rw [hbits'_nat, hop_e_nat]; omega
        simp only [hlt_i, decide_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
        rw [vcStmtGen_block_cons_mk]
        have h_inCap6 : 6 ≤ b.ctx.inCap := by
          have := b.ctx.hin0; have := b.ctx.hinCap; omega
        refine inffast_refill_byte_step_vc hm.hin_buf hm.hin_bounds.1 (by omega) (by omega)
          hm.hrv_in rfl rfl ?_
        intro hold1_bv
        let hold1 := hold1_bv.toNat
        have hhold1_lt : hold1 < 2 ^ 64 := BitVec.isLt _
        have hhold1_bv : hold1_bv = BitVec.ofNat IntKind.u64.bits hold1 := by
          apply BitVec.eq_of_toNat_eq
          simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold1_lt]; rfl
        rw [hhold1_bv]
        refine inffast_refill_fb1_vc hm.hin_buf (by have := hm.hin_bounds.1; omega)
          (by omega) (by omega)
          (fun hlt1 => ⟨by omega, by omega⟩) rfl rfl rfl rfl ?_
        intro hold2_bv
        let inPos2 := if bits' + 8 < op_e then inPos + 1 + 1 else inPos + 1
        let bits2 := if bits' + 8 < op_e then bits' + 8 + 8 else bits' + 8
        let hold2 := hold2_bv.toNat
        have hhold2_lt : hold2 < 2 ^ 64 := BitVec.isLt _
        have hhold2_bv : hold2_bv = BitVec.ofNat IntKind.u64.bits hold2 := by
          apply BitVec.eq_of_toNat_eq
          simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhold2_lt]; rfl
        rw [hhold2_bv]
        rw [vcStmtListGen_nil_mk]
        dsimp only
        simp only [InffastRegs.length_toEnv, List.length_nil]
        rw [exitBlock_inffastRegs _ 27 0 rfl rfl]
        have hconserve_shift1 :
            ∀ a c : Nat, 8 * ((a + 1 : Nat) : Int) - ((c + 8 : Nat) : Int) = 8 * (a : Int) - (c : Int) :=
          inffast_conserve_shift
        have hcons_e' : 8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
          have h0 := hent.hconserve; simp only [↓reduceIte] at h0
          have hbits'_le : bits' ≤ bits := hbits'_eq ▸ Nat.sub_le bits bitsv
          exact Int.le_trans h0 (Int.sub_le_sub_left (Int.ofNat_le.mpr hbits'_le) (8 * (inPos : Int)))
        have hin2_ge : inPos ≤ inPos2 := by
          dsimp only [inPos2]; split
          · exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)
          · exact Nat.le_add_right _ 1
        have hin2_le : inPos2 ≤ inPos0_it + 6 := by
          dsimp only [inPos2]; split
          · have h5 : 8 * ((inPos - inPos0_it : Nat) : Int) ≤ 35 + ((bits' + 8 : Nat) : Int) := by omega
            omega
          · omega
        have hop_le_b2 : op_e ≤ bits2 := by
          dsimp only [bits2]; split <;> omega
        have hb2_lt32 : bits2 < 32 := by
          dsimp only [bits2]; split <;> omega
        have hcons2_eq : 8 * (inPos2 : Int) - (bits2 : Int) = 8 * (inPos : Int) - (bits' : Int) := by
          dsimp only [inPos2, bits2]; split
          · rw [hconserve_shift1, hconserve_shift1]
          · rw [hconserve_shift1]
        have hcons2 : 8 * (inPos2 : Int) - (bits2 : Int) ≥
            8 * (b.ctx.inOff0.toInt : Int) - (b.ctx.bits0 : Int) + 1 := by
          rw [hcons2_eq]; exact hconserve_c
        have hcons2_e : 8 * (inPos2 : Int) - (bits2 : Int) ≥
            8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
          rw [hcons2_eq]; exact hcons_e'
        exact afterDistRefill inPos2 bits2 hold2 hin2_ge hin2_le hop_le_b2 hb2_lt32 hhold2_lt hcons2 hcons2_e hcons2_eq
      · have hlt_i : ¬ (((BitVec.ofNat IntKind.u32.bits bits').toNat : Int) <
            (BitVec.ofNat IntKind.u32.bits (opv &&& 15)).toNat) := by
          dsimp only [op_e] at *; rw [hbits'_nat, hop_e_nat]; omega
        simp only [hlt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
        rw [hm.hrv_in]
        have hcons_e' : 8 * (inPos : Int) - (bits' : Int) ≥ 8 * (b.inPos0 : Int) - (b.bits0 : Int) + 1 := by
          have h0 := hent.hconserve; simp only [↓reduceIte] at h0
          have hbits'_le : bits' ≤ bits := hbits'_eq ▸ Nat.sub_le bits bitsv
          exact Int.le_trans h0 (Int.sub_le_sub_left (Int.ofNat_le.mpr hbits'_le) (8 * (inPos : Int)))
        exact afterDistRefill inPos bits' hold' (Nat.le_refl _) (by omega) (by omega)
          hbits'_lt32 hhold'_lt hconserve_c hcons_e' rfl
    · intro h0; exfalso; apply h0; intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_and, hopv_u32_nat] at this; exact h16_ne this
  · -- Case 2: `op & 16 == 0 ∧ op & 64 == 0` -> subtable `goto dodist`
    have hband64_nat :
        ((BitVec.ofNat IntKind.u32.bits opv &&&
            BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 64).toInt).toNat : Int) = 0 := by
      rw [BitVec.toNat_and, hopv_u32_nat, h64_u32, h64_eq]; rfl
    constructor
    · intro hnz; exfalso; apply hnz; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hopv_u32_nat]; exact h16_eq
    · intro _
      rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_op]; vc_unfold
      constructor
      · intro _; rw [vcStmtGen_block_cons_mk]
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
        rw [InffastRegs.lookup_here]; vc_unfold_to_loop
        rw [InffastRegs.lookup_dcode, hm.hrv_dcode, b.ctx.hdcodeVal]; vc_unfold_to_loop
        refine vcExprR_here_val (rv := { rv_c with dcode := .ptr b.ctx.dcBid b.ctx.dcOff })
          htags hrv_here hst_here' ?_
        vc_unfold
        have hadd1 : Sem.applyBinary zlibPointerConfig prog.tags m .add
            (.ptr b.ctx.dcBid b.ctx.dcOff) codeConstPtrTy
            (.int .u16 (BitVec.ofNat IntKind.u16.bits valv)) (.int .u16) =
            some (.ptr b.ctx.dcBid (Int64.ofInt (b.ctx.dcOff.toInt + (valv * 4 : Nat))),
              codeConstPtrTy.unqual) := by
          refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
          have hvn : (BitVec.ofNat IntKind.u16.bits valv).toNat = valv := by
            rw [BitVec.toNat_ofNat, hu16_bits, Nat.mod_eq_of_lt (by omega)]
          rw [hvn]
          have hvalv_le_dcnt : valv ≤ b.ctx.dcnt := by
            rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt
            have := Nat.one_le_pow opv 2 (by decide); omega
          exact evalPtrAdd_codeTable hdc_ptr hvalv_le_dcnt rfl
        rw [hadd1]; vc_unfold
        rw [InffastRegs.lookup_hold]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        dsimp only [rv_c]; vc_unfold
        rw [hopv_u32_nat]
        have hopv_le14 : opv ≤ 14 := by have := b.ctx.hdbits.1; omega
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
        have hidx'_ge : 2 ^ b.ctx.distbits ≤ idx' := by omega
        have hidx'_lt : idx' < b.ctx.dcnt := by
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hsub_cnt; omega
        let hereOff' := Int64.ofInt (b.ctx.dcOff.toInt + (idx' * 4 : Nat))
        have hadd2 : Sem.applyBinary zlibPointerConfig prog.tags m .add
            (.ptr b.ctx.dcBid (Int64.ofInt (b.ctx.dcOff.toInt + (valv * 4 : Nat))))
            codeConstPtrTy (.int .u64 extraBv) (.int .u64) =
            some (.ptr b.ctx.dcBid hereOff', codeConstPtrTy.unqual) := by
          refine applyBinary_codeConstPtr_add (hk2 := rfl) ?_
          have h1 := evalPtrAdd_codeTable_add hdc_ptr (el := .const_ codeCTy) (i := valv) (j := extraBv.toNat) (by omega) rfl
          dsimp only [hereOff', idx']; exact h1
        rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from rfl]
        dsimp only [extraBv] at hadd2; rw [hadd2]; vc_unfold
        rw [InffastRegs.lookup_here]; vc_unfold
        refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩; rintro bv' rfl
        rw [InffastRegs.set_here]
        rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
        let rv' : InffastRegs := { rv_c with here := .ptr b.ctx.dcBid hereOff' }
        have hhereOff'_toInt : hereOff'.toInt = b.ctx.dcOff.toInt + (idx' * 4 : Nat) := by
          rcases hdc_ptr with ⟨_, _, _, _, _, _, blk, hptr, _, hin, _, _⟩; cases hptr
          have h0 := (inBounds_iff.mp hin).1; have hbnd := (inBounds_iff.mp hin).2
          have h63 := blk.sizeLt; rw [ptrDiffLimit_val] at h63
          exact int64_ofInt_toInt (by omega) (by omega)
        have hisRoot_t : idx < 2 ^ b.ctx.distbits := by
          rcases hdc_ptr with ⟨_, _, _, _, _, _, _, hptr, _, _, _, _⟩; cases hptr
          exact of_decide_eq_true (hisRoot ▸ rfl)
        have hbits'_root : (if idx' < 2 ^ b.ctx.distbits then 15 else 15 - b.ctx.distbits) ≤ bits' := by
          have hnot : ¬ (idx' < 2 ^ b.ctx.distbits) := by omega
          simp only [hnot, ↓reduceIte]
          simp only [hisRoot_t, ↓reduceIte] at hbits_ge
          omega
        have hpot'' : 8 * ((inPos - inPos0_it : Nat) : Int) - (bits' : Int) ≤
            (if idx' < 2 ^ b.ctx.distbits then 20 else 20 + (b.ctx.distbits : Int)) := by
          have hnot : ¬ (idx' < 2 ^ b.ctx.distbits) := by omega
          simp only [hnot, ↓reduceIte]
          simp only [hisRoot_t, ↓reduceIte] at hpot
          omega
        dsimp only
        rw [← b.ctx.hdcodeVal, ← hm.hrv_dcode]
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv' 27 0 rfl rfl]
        have hent' : LoopEntryOK b m inPos outPos bits' true true :=
          hent.with_in_bits (Nat.le_refl _) (by have := hent.hconserve; simp only [↓reduceIte] at this ⊢; omega)
        exact hk_goto rv' bits' hold' idx' hereOff' { hm_c with } hent' hbits'_root hpot'' hidx'_lt
          hhereOff'_toInt rfl hrv_len (by omega)
      · intro h0; exfalso; rw [hband64_nat] at h0; exact h0 (by decide)
  · -- Case 3: `op & 16 == 0 ∧ op & 64 != 0` -> `BAD`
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
        refine inffast_msg_bad_vc h (rv := rv_c) (str := "invalid distance code") (by decide) (by decide)
          (m0 := b.mEntry) (outOff0 := Int64.ofNat b.outPos0)
          hent.hm_next b.hm0.hstrm.lt_nextBlock b.hm0.hout_buf.lt_nextBlock b.hm0.hstate.lt_nextBlock
          b.ctx.hsb_st b.ctx.hob_sb.symm b.ctx.hob_st.symm hob_e_some hmut_ob_e' hcb
          (by have h0 := b.hm0.hstrm; rwa [b.hprog] at h0) b.hm0.hstrm_state
          (by have h0 := b.hm0.hstate; rwa [b.hprog] at h0) b.hm0.hstate_sane
          hm.hrv_strm hm.hrv_state ?_
        intro m' strmVals' stateVals' hm_next' heff_e' hstrm' hstrm_state' hstate' hstate_mode'
          hstate_sane' hmsg' hcb' hpres'
        dsimp only; simp only [List.length_nil]
        rw [show List.length _ = 27 from rfl, exitBlock_inffastRegs rv_c 27 0 rfl rfl]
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
        have hent' : LoopEntryOK b m' inPos outPos bits' true false := hent.of_eff hm_next' heff_e_c (Nat.le_refl _)
          (by have := hent.hconserve; simp only [↓reduceIte] at this ⊢; omega)
          (by intro hne; exfalso; apply hne
              have hr := structAt_readNatField?_eq_u32 hm'.hstate rfl (by rfl) hm'.hstate_mode
              simpa using hr)
          (fun _ => msg_fresh_of_shape hm'.hstrm hmsg')
            (fun h => hob_eq_m.trans (hent.hob_e h))
        exact hk_brk m' rv_c inPos bits' hold' strmVals' stateVals' false hm' hent'

end Zlib.Proof

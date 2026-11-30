import Zlib.Proof.Inffast.Ctx

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

/-! ### 3a. `inflate_fast` Leave Epilogue (`ss[45..55]`) and Prologue (`ss[0..41]`) -/

def inffastBodyStmts : List CStmt :=
  match inffastTU_fn_inflate_fast.body with
  | .block ss => ss
  | _ => []

def inffastLeaveStmts : List CStmt := inffastBodyStmts.drop 45
def inffastLeaveAnn : List AnnStmt := AnnStmt.ofCStmtList inffastLeaveStmts

theorem inffastLeaveAnn_eq :
    inffastLeaveAnn = [
      AnnStmt.expr (CExpr.assign .eq (CExpr.var "len") (CExpr.binary .shr (CExpr.var "bits") (CExpr.lit 3))),
      AnnStmt.expr (CExpr.assign .subEq (CExpr.var "in") (CExpr.var "len")),
      AnnStmt.expr (CExpr.assign .subEq (CExpr.var "bits") (CExpr.binary .shl (CExpr.var "len") (CExpr.lit 3))),
      AnnStmt.expr (CExpr.assign .andEq (CExpr.var "hold")
        (CExpr.binary .sub (CExpr.binary .shl (CExpr.lit 1 .u32 .U) (CExpr.var "bits")).paren (CExpr.lit 1))),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "strm").arrow "next_in") (CExpr.var "in")),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "strm").arrow "next_out") (CExpr.var "out")),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "strm").arrow "avail_in")
        (CExpr.cast (.int .u32)
          ((CExpr.binary .lt (CExpr.var "in") (CExpr.var "last")).cond
              (CExpr.binary .add (CExpr.lit 5) (CExpr.binary .sub (CExpr.var "last") (CExpr.var "in")).paren)
              (CExpr.binary .sub (CExpr.lit 5) (CExpr.binary .sub (CExpr.var "in") (CExpr.var "last")).paren)).paren)),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "strm").arrow "avail_out")
        (CExpr.cast (.int .u32)
          ((CExpr.binary .lt (CExpr.var "out") (CExpr.var "end")).cond
              (CExpr.binary .add (CExpr.lit 257) (CExpr.binary .sub (CExpr.var "end") (CExpr.var "out")).paren)
              (CExpr.binary .sub (CExpr.lit 257) (CExpr.binary .sub (CExpr.var "out") (CExpr.var "end")).paren)).paren)),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "state").arrow "hold") (CExpr.var "hold")),
      AnnStmt.expr (CExpr.assign .eq ((CExpr.var "state").arrow "bits") (CExpr.var "bits")),
      AnnStmt.returnStmt none
    ] := rfl

theorem inffastLeaveAnn_erase :
    AnnStmt.eraseList inffastLeaveAnn = inffastLeaveStmts := rfl

theorem InffastMut.of_writeStrm {ctx : InffastCtx} {rv : InffastRegs} {m m' : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {prog0 is64 : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals prog0 is64)
    {fld : String} {fd : FieldDesc} {v : Val}
    (_hf : zStreamSchema.field? fld = some fd)
    (hne_state : fld ≠ "state")
    (h36 : fd.off + fd.sz ≤ 12 ∨ (24 ≤ fd.off ∧ fd.off + fd.sz ≤ 36))
    (hstrm' : StructAt ctx.prog.tags m' ctx.sb ctx.soff zStreamSchema true (strmVals.set fld v))
    (hmut : MemMutRange m m' ctx.sb (ctx.soff.toInt.toNat + fd.off) (ctx.soff.toInt.toNat + fd.off + fd.sz))
    (hmsg_ok' : mode = 16209 →
      ∃ msg bmsg, (strmVals.set fld v) "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ ctx.ob ∧ bmsg ≠ ctx.sb ∧ bmsg ≠ ctx.stBid ∧ CString m msg ∧
        ∃ blk, m.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ ctx.mInit.nextBlock ≤ bmsg) :
    InffastMut ctx rv m' os inPos outPos bits hold mode (strmVals.set fld v) stateVals prog0 is64 := by
  have hb_some : (m.blocks ctx.sb).isSome = true := by
    rcases hm.hstrm.blk_some with ⟨_, h⟩; simp [h]
  have heff' : LocalEffect ctx.mInit m' ctx.osInit os
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    rcases h36 with h12 | ⟨h24, h36'⟩
    · have hmut12 : MemMutRange m m' ctx.sb ctx.soff.toInt.toNat (ctx.soff.toInt.toNat + 12) :=
        hmut.widen (by omega) (by omega)
      refine LocalEffect.step_memMutRange hm.heff hmut12 hb_some ctx.mutRanges_touches_sb (fun i hi1 hi2 => ?_)
      exact ⟨(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12),
        by simp [inffastMutRanges], rfl, hi1, hi2⟩
    · have hmut24 : MemMutRange m m' ctx.sb (ctx.soff.toInt.toNat + 24) (ctx.soff.toInt.toNat + 36) :=
        hmut.widen (by omega) (by omega)
      refine LocalEffect.step_memMutRange hm.heff hmut24 hb_some ctx.mutRanges_touches_sb (fun i hi1 hi2 => ?_)
      exact ⟨(ctx.sb, ctx.soff.toInt.toNat + 24, ctx.soff.toInt.toNat + 36),
        by simp [inffastMutRanges], rfl, hi1, hi2⟩
  refine ⟨Nat.le_trans hm.hm_next hmut.1, hm.hos, heff', hm.hin_bounds, hm.hout_bounds,
    hm.hbits_bound, hm.hhold_bound, hm.hconserve, hm.hmode, ?_, hstrm', ?_,
    hm.hstate.of_memMut_ne hmut ctx.hsb_st.symm, hm.hstate_mode, hm.hstate_sane,
    hm.hin_buf.of_memMut_ne hmut ctx.hib_sb, hm.hout_buf.of_memMut_ne hmut ctx.hob_sb,
    ?_, ?_, hm.hrv_strm, hm.hrv_start, hm.hrv_state, hm.hrv_in, hm.hrv_last,
    hm.hrv_out, hm.hrv_beg, hm.hrv_end, hm.hrv_wsize, hm.hrv_whave, hm.hrv_wnext,
    hm.hrv_window, hm.hrv_back, hm.hrv_hold, hm.hrv_hold8, hm.hrv_bits, hm.hrv_lcode,
    hm.hrv_dcode, hm.hrv_lmask, hm.hrv_dmask, hm.hrv_last8, hm.hrv_end8,
    fun h => (hmut.2.1 ctx.ob ctx.hob_sb).trans (hm.hob_same h)⟩
  · refine ⟨fun hm_bad => ?_, fun hne => ?_⟩
    · obtain ⟨msg, bmsg, hmv, hmp, h1, h2, h3, hcs, blk, hblk, hgk, hro, hfr⟩ := hmsg_ok' hm_bad
      exact ⟨msg, bmsg, hmv, hmp, h1, h2, h3,
        cstring_congr_block (by rw [hmp]; rfl) (hmut.2.1 bmsg h2) hcs,
        blk, by rw [hmut.2.1 bmsg h2]; exact hblk, hgk, hro, hfr⟩
    · have hmut36 : MemMutRange m m' ctx.sb ctx.soff.toInt.toNat (ctx.soff.toInt.toNat + 36) :=
        hmut.widen (by omega) (by omega)
      rcases ctx.hstrm0_cell with ⟨_, _, blk0, hpt0, hblk0, _, hin0, _⟩
      cases hpt0
      obtain ⟨blk, hblk, hmeta0, _⟩ := hm.heff.2.2.2.1 ctx.sb blk0 hblk0
        (Or.inl ctx.mutRanges_touches_sb) id
      obtain ⟨blk', hblk', hmeta', hbytes'⟩ := hmut36.2.2 blk hblk
      have hin0' := inBounds_iff.mp hin0
      have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := by
        rw [ctx.htags]; exact sizeofTy_z_stream_s
      rw [hsz_z, ← hmeta0.1] at hin0'
      have hlt63 : ctx.soff.toInt + 48 < 2 ^ 63 := by
        have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      let off_msg := Int64.ofInt (ctx.soff.toInt + 48)
      have hoff_eq : off_msg.toInt = ctx.soff.toInt + 48 := int64_ofInt_toInt (by omega) hlt63
      have hfd_msg : zStreamSchema.field? "msg" = some ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩ := rfl
      have hfl : fieldLayout? ctx.prog.tags (.structTy "z_stream_s") "msg" =
          some (48, .ptr (.const_ (.int .i8))) :=
        (ctx.htags ▸ zStreamLayoutOK).fieldLayout?_some rfl hfd_msg
      have hin_m : Mem.inBounds blk off_msg 8 = true := inBounds_iff.mpr ⟨by omega, by omega⟩
      have hin_m' : Mem.inBounds blk' off_msg 8 = true := by simpa [Mem.inBounds, hmeta'.1] using hin_m
      have hrb : m'.readBytes ctx.sb off_msg 8 = m.readBytes ctx.sb off_msg 8 := by
        rw [readBytes_of_bounds hblk' hin_m', readBytes_of_bounds hblk hin_m]
        apply congrArg some; apply List.map_congr_left
        intro i hi_mem; have hlt := List.mem_range.mp hi_mem
        exact hbytes' (off_msg.toInt.toNat + i) (Or.inr (by omega))
      have hal : ∀ al, Mem.isAligned blk' off_msg al = Mem.isAligned blk off_msg al := fun al => by
        simp [Mem.isAligned, hmeta'.2.2.2.2]
      have hrv_eq : Sem.readVal ctx.prog.tags m' ctx.sb off_msg (.ptr (.const_ (.int .i8))) =
          Sem.readVal ctx.prog.tags m ctx.sb off_msg (.ptr (.const_ (.int .i8))) := by
        unfold Sem.readVal
        simp only [CTy.unqual, hblk, hblk', hal, bind, Option.bind]
        rw [hrb]
      have hrd_eq : readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "msg" =
          readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" "msg" := by
        unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv_eq
      exact hrd_eq.trans (hm.hmsg_ok.2 hne)
  · simp only [FieldVals.set, hne_state.symm, beq_iff_eq, ↓reduceIte]; exact hm.hstrm_state
  · intro hbt hwh
    exact (hm.hback_win hbt hwh).of_memMut_ne hmut ctx.hob_sb
  · intro hbf wb hwb hwh
    have hwb_ne : wb ≠ ctx.sb := by
      rcases ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb0, _, _, hwb0, _, _, _, hne_sb, _⟩
      · omega
      · rw [hwb] at hwb0; cases hwb0; exact hne_sb
    exact (hm.hwin_buf hbf wb hwb hwh).of_memMut_ne hmut hwb_ne

theorem InffastMut.of_writeState {ctx : InffastCtx} {rv : InffastRegs} {m m' : Mem} {os : OSState}
    {inPos outPos bits hold mode mode' : Nat} {strmVals stateVals : FieldVals}
    {prog0 is64 : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals prog0 is64)
    {fld : String} {fd : FieldDesc} {v : Val}
    (_hf : inflateStateSchema.field? fld = some fd)
    (hne_sane : fld ≠ "sane")
    (hmut_range : (8 ≤ fd.off ∧ fd.off + fd.sz ≤ 12) ∨ (96 ≤ fd.off ∧ fd.off + fd.sz ≤ 108))
    (hstate' : StructAt ctx.prog.tags m' ctx.stBid 0 inflateStateSchema true (stateVals.set fld v))
    (hmut : MemMutRange m m' ctx.stBid ((0 : Int64).toInt.toNat + fd.off) ((0 : Int64).toInt.toNat + fd.off + fd.sz))
    (hmode' : mode' = 16200 ∨ mode' = 16191 ∨ mode' = 16209)
    (hmsg_ok' : (mode' = 16209 →
      ∃ msg bmsg, strmVals "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ ctx.ob ∧ bmsg ≠ ctx.sb ∧ bmsg ≠ ctx.stBid ∧ CString m msg ∧
        ∃ blk, m.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ ctx.mInit.nextBlock ≤ bmsg) ∧
      (mode' ≠ 16209 →
        readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" "msg" =
          readField? ctx.prog.tags ctx.mInit (.ptr ctx.sb ctx.soff) "z_stream_s" "msg"))
    (hstate_mode' : (stateVals.set fld v) "mode" = some (.int .u32 (BitVec.ofNat 32 mode'))) :
    InffastMut ctx rv m' os inPos outPos bits hold mode' strmVals (stateVals.set fld v) prog0 is64 := by
  have h0 : (0 : Int64).toInt.toNat = 0 := rfl
  rw [h0, Nat.zero_add] at hmut
  have hb_some : (m.blocks ctx.stBid).isSome = true := by
    rcases hm.hstate.blk_some with ⟨_, h⟩; simp [h]
  have heff' : LocalEffect ctx.mInit m' ctx.osInit os
      (inffastMutRanges ctx.sb ctx.soff ctx.ob ctx.outOff0 ctx.outCap ctx.stBid)
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    refine LocalEffect.step_memMutRange hm.heff hmut hb_some ctx.mutRanges_touches_st (fun i hi1 hi2 => ?_)
    rcases hmut_range with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(ctx.stBid, 8, 12), by simp [inffastMutRanges], rfl, ?_, ?_⟩
      · exact Nat.le_trans h1 hi1
      · exact Nat.lt_of_lt_of_le hi2 h2
    · refine ⟨(ctx.stBid, 96, 108), by simp [inffastMutRanges], rfl, ?_, ?_⟩
      · exact Nat.le_trans h1 hi1
      · exact Nat.lt_of_lt_of_le hi2 h2
  refine ⟨Nat.le_trans hm.hm_next hmut.1, hm.hos, heff', hm.hin_bounds, hm.hout_bounds,
    hm.hbits_bound, hm.hhold_bound, hm.hconserve, hmode', ?_,
    hm.hstrm.of_memMut_ne hmut ctx.hsb_st, hm.hstrm_state, hstate', hstate_mode', ?_,
    hm.hin_buf.of_memMut_ne hmut ctx.hib_st, hm.hout_buf.of_memMut_ne hmut ctx.hob_st,
    ?_, ?_, hm.hrv_strm, hm.hrv_start, hm.hrv_state, hm.hrv_in, hm.hrv_last,
    hm.hrv_out, hm.hrv_beg, hm.hrv_end, hm.hrv_wsize, hm.hrv_whave, hm.hrv_wnext,
    hm.hrv_window, hm.hrv_back, hm.hrv_hold, hm.hrv_hold8, hm.hrv_bits, hm.hrv_lcode,
    hm.hrv_dcode, hm.hrv_lmask, hm.hrv_dmask, hm.hrv_last8, hm.hrv_end8,
    fun h => (hmut.2.1 ctx.ob ctx.hob_st).trans (hm.hob_same h)⟩
  · refine ⟨fun hm_bad => ?_, fun hne => ?_⟩
    · obtain ⟨msg, bmsg, hmv, hmp, h1, h2, h3, hcs, blk, hblk, hgk, hro, hfr⟩ := hmsg_ok'.1 hm_bad
      exact ⟨msg, bmsg, hmv, hmp, h1, h2, h3,
        cstring_congr_block (by rw [hmp]; rfl) (hmut.2.1 bmsg h3) hcs,
        blk, by rw [hmut.2.1 bmsg h3]; exact hblk, hgk, hro, hfr⟩
    · exact (readField?_blocks_eq_same (hmut.2.1 ctx.sb ctx.hsb_st)).trans (hmsg_ok'.2 hne)
  · simp only [FieldVals.set, hne_sane.symm, beq_iff_eq, ↓reduceIte]; exact hm.hstate_sane
  · intro hbt hwh
    exact (hm.hback_win hbt hwh).of_memMut_ne hmut ctx.hob_st
  · intro hbf wb hwb hwh
    have hwb_ne : wb ≠ ctx.stBid := by
      rcases ctx.hback_spec.1 hbf with ⟨_, _, hwh0, _⟩ | ⟨wb0, _, _, hwb0, hne_st, _⟩
      · omega
      · rw [hwb] at hwb0; cases hwb0; exact hne_st
    exact (hm.hwin_buf hbf wb hwb hwh).of_memMut_ne hmut hwb_ne

theorem int64_bmod_eq (z : Int) (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    z.bmod (2 ^ 64) = z :=
  (BitVec.toInt_ofInt (n := 64) z).symm.trans (int64_ofInt_toInt hlo hhi)

theorem vcBinary_add_i32_i64 {cfg tags m}
    (a : BitVec IntKind.i32.bits) (b : BitVec IntKind.i64.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .i64 b) (.int .i64) K ↔
      (IntKind.i64.inRange ((BitVec.ofInt 64 a.toInt).toInt + (BitVec.ofInt 64 b.toInt).toInt) = true ∧
        K (.int .i64 (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 b.toInt)) (.int .i64)) := by
  rw [vcBinary_int]
  unfold vcIntBinOp
  change (true = true → IntKind.i64.inRange ((BitVec.ofInt 64 a.toInt).toInt + (BitVec.ofInt 64 b.toInt).toInt) = true) ∧
      K (.int .i64 (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 b.toInt)) (.int .i64) ↔ _
  simp only [true_implies]

theorem vcBinary_sub_i32_i64 {cfg tags m}
    (a : BitVec IntKind.i32.bits) (b : BitVec IntKind.i64.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .i32 a) (.int .i32) (.int .i64 b) (.int .i64) K ↔
      (IntKind.i64.inRange ((BitVec.ofInt 64 a.toInt).toInt - (BitVec.ofInt 64 b.toInt).toInt) = true ∧
        K (.int .i64 (BitVec.ofInt 64 a.toInt - BitVec.ofInt 64 b.toInt)) (.int .i64)) := by
  rw [vcBinary_int]
  unfold vcIntBinOp
  change (true = true → IntKind.i64.inRange ((BitVec.ofInt 64 a.toInt).toInt - (BitVec.ofInt 64 b.toInt).toInt) = true) ∧
      K (.int .i64 (BitVec.ofInt 64 a.toInt - BitVec.ofInt 64 b.toInt)) (.int .i64) ↔ _
  simp only [true_implies]

theorem vcCast_i64_u32 {m} (z : Int) (n : Nat)
    (hz : (BitVec.ofInt 64 z).toInt = (n : Int))
    {K : Val → CTy → Prop} :
    vcCast m (.int .u32) (.int .i64 (BitVec.ofInt 64 z)) K ↔
      K (.int .u32 (BitVec.ofNat 32 n)) (.int .u32) := by
  have h : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt 64 z).toInt = BitVec.ofNat 32 n := by
    rw [hz]; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  change K (.int .u32 (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt 64 z).toInt)) (.int .u32) ↔ _
  rw [h]

theorem vcCast_u64_u64 {m} (bv : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u64) (.int .u64 bv) K ↔ K (.int .u64 bv) (.int .u64) := by
  have h : BitVec.ofInt IntKind.u64.bits (bv.toNat : Int) = bv := by
    apply BitVec.eq_of_toNat_eq
    simp [IntKind.bits]
    exact bv.isLt
  change K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv.toNat : Int))) (.int .u64) ↔ _
  rw [h]

theorem vcBinary_bitAnd_u64_u32 {cfg tags m}
    (a : BitVec IntKind.u64.bits) (b : BitVec IntKind.u32.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .u64 a) (.int .u64) (.int .u32 b) (.int .u32) K ↔
      K (.int .u64 (a &&& BitVec.ofInt IntKind.u64.bits (b.toNat : Int))) (.int .u64) := by
  rw [vcBinary_int]
  unfold vcIntBinOp
  change (True ∧ K (.int .u64 (BitVec.ofInt IntKind.u64.bits (a.toNat : Int) &&&
      BitVec.ofInt IntKind.u64.bits (b.toNat : Int))) (.int .u64)) ↔ _
  have ha : BitVec.ofInt IntKind.u64.bits (a.toNat : Int) = a := by
    apply BitVec.eq_of_toNat_eq
    simp [IntKind.bits]
    exact a.isLt
  rw [ha, true_and]

theorem availInExpr_vc {ctx : InffastCtx} {rv : InffastRegs} {m : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {prog0 : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals prog0 false)
    {contracts : ContractEnv} {baseEnv : Env} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    (hmv_in : "in" ∉ mv) (hmv_last : "last" ∉ mv)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u32 (BitVec.ofNat 32 (ctx.inCap - inPos))) (.int .u32)
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts baseEnv
      { regs := rv.toEnv, stack := [], mem := m, os := os } mv mh
      (CExpr.cast (.int .u32)
        (CExpr.paren
          (CExpr.cond
            (CExpr.binary .lt (.var "in") (.var "last"))
            (CExpr.binary .add (.lit 5 .i32 .none .dec none)
              (CExpr.paren (CExpr.binary .sub (.var "last") (.var "in"))))
            (CExpr.binary .sub (.lit 5 .i32 .none .dec none)
              (CExpr.paren (CExpr.binary .sub (.var "in") (.var "last"))))))) K := by
  rcases hm.hin_buf with ⟨blk_i, _, _, _, _⟩
  have hin_b := hm.hin_bounds
  have hin0 := ctx.hin0
  have hinCap := ctx.hinCap
  have hin_lt63 : (ctx.inCap : Int) < 2 ^ 63 := by
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hinOff0_nonneg := ctx.hinOff0_nonneg
  have hinPos_64 : (Int64.ofNat inPos).toInt = inPos := int64_ofNat_toInt (by omega)
  have hlast_64 : (Int64.ofNat (ctx.inCap - 5)).toInt = (ctx.inCap - 5 : Nat) :=
    int64_ofNat_toInt (by omega)
  vc_unfold
  simp only [InffastRegs.lookup_in, hm.hrv_in]
  vc_unfold
  simp only [InffastRegs.lookup_last, hm.hrv_last]
  vc_unfold
  rw [vcBinary_ptr_ptr_lt]
  simp only [Sem.applyBinary, isPtr_ptr, Bool.true_or, ↓reduceIte]
  rw [hm.hin_buf.evalPtrCmp_lt (p1 := inPos) (p2 := ctx.inCap - 5)
    (by rw [hinPos_64]) (by rw [hlast_64]) (by omega) (by omega)]
  by_cases hlt : inPos < ctx.inCap - 5
  · simp only [hlt, decide_true, ↓reduceIte, Option.map_some, vcBranch_int]
    refine ⟨hmv_in, hmv_last, fun _ => ?_, fun h => absurd h (by decide)⟩
    simp only [vcExprR_var_mk,
      vcVarCont_some, InffastRegs.lookup_last, hm.hrv_last, InffastRegs.lookup_in, hm.hrv_in,
      isScalarPlaceTy_ptr, CTy.decay, val_ptr_ne_undef, not_false_eq_true, List.not_mem_nil,
      true_and]
    have hdiff := hm.hin_buf.evalPtrDiff (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
      (el := .const_ (.int .u8)) (p1 := ctx.inCap - 5) (p2 := inPos)
      (by rw [hlast_64]) (by rw [hinPos_64]) (by omega) (by omega) rfl
    rw [vcBinary_ptr_ptr_sub]
    simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self,
      ↓reduceIte]
    rw [hdiff]
    dsimp only [Option.map_some]
    rw [vcBinary_add_i32_i64]
    have hd : (BitVec.ofInt IntKind.i64.bits ((ctx.inCap - 5 : Nat) - inPos)).toInt =
        (ctx.inCap - 5 : Nat) - inPos :=
      int64_ofInt_toInt (by omega) (by omega)
    have hd_64 : (BitVec.ofInt 64 ((ctx.inCap - 5 : Nat) - inPos)).toInt =
        (ctx.inCap - 5 : Nat) - inPos := hd
    have h5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := rfl
    have h5_64 : (BitVec.ofInt 64 5).toInt = 5 := rfl
    have hr2 : (BitVec.ofInt 64 ((ctx.inCap - inPos : Nat) : Int)).toInt = ((ctx.inCap - inPos : Nat) : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [h5, hd]
    have hbv : BitVec.ofInt 64 5 + BitVec.ofInt 64 ((ctx.inCap - 5 : Nat) - inPos) =
        BitVec.ofInt 64 ((ctx.inCap - inPos : Nat) : Int) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_add, h5_64, hd_64, hr2, int64_bmod_eq _ (by omega) (by omega)]
      omega
    refine ⟨?_, ?_⟩
    · rw [h5_64, hd_64]
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rw [hbv, vcCast_i64_u32 _ (ctx.inCap - inPos) hr2]
      exact hk
  · simp only [hlt, decide_false, Option.map_some, vcBranch_int]
    refine ⟨hmv_in, hmv_last, fun h => absurd h (by decide), fun _ => ?_⟩
    simp only [vcExprR_var_mk,
      vcVarCont_some, InffastRegs.lookup_in, hm.hrv_in, InffastRegs.lookup_last, hm.hrv_last,
      isScalarPlaceTy_ptr, CTy.decay, val_ptr_ne_undef, not_false_eq_true, List.not_mem_nil,
      true_and]
    have hdiff := hm.hin_buf.evalPtrDiff (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
      (el := .const_ (.int .u8)) (p1 := inPos) (p2 := ctx.inCap - 5)
      (by rw [hinPos_64]) (by rw [hlast_64]) (by omega) (by omega) rfl
    rw [vcBinary_ptr_ptr_sub]
    simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self,
      ↓reduceIte]
    rw [hdiff]
    dsimp only [Option.map_some]
    rw [vcBinary_sub_i32_i64]
    have hd : (BitVec.ofInt IntKind.i64.bits (inPos - (ctx.inCap - 5 : Nat))).toInt =
        inPos - (ctx.inCap - 5 : Nat) :=
      int64_ofInt_toInt (by omega) (by omega)
    have hd_64 : (BitVec.ofInt 64 (inPos - (ctx.inCap - 5 : Nat))).toInt =
        inPos - (ctx.inCap - 5 : Nat) := hd
    have h5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := rfl
    have h5_64 : (BitVec.ofInt 64 5).toInt = 5 := rfl
    have hr2 : (BitVec.ofInt 64 ((ctx.inCap - inPos : Nat) : Int)).toInt = ((ctx.inCap - inPos : Nat) : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [h5, hd]
    have hbv : BitVec.ofInt 64 5 - BitVec.ofInt 64 (inPos - (ctx.inCap - 5 : Nat)) =
        BitVec.ofInt 64 ((ctx.inCap - inPos : Nat) : Int) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, h5_64, hd_64, hr2, int64_bmod_eq _ (by omega) (by omega)]
      omega
    refine ⟨?_, ?_⟩
    · rw [h5_64, hd_64]
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rw [hbv, vcCast_i64_u32 _ (ctx.inCap - inPos) hr2]
      exact hk

theorem availOutExpr_vc {ctx : InffastCtx} {rv : InffastRegs} {m : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {prog0 : Bool}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals prog0 false)
    {contracts : ContractEnv} {baseEnv : Env} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    (hmv_out : "out" ∉ mv) (hmv_end : "end" ∉ mv)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .u32 (BitVec.ofNat 32 (ctx.outCap - outPos))) (.int .u32)
      { regs := rv.toEnv, stack := [], mem := m, os := os } [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts baseEnv
      { regs := rv.toEnv, stack := [], mem := m, os := os } mv mh
      (CExpr.cast (.int .u32)
        (CExpr.paren
          (CExpr.cond
            (CExpr.binary .lt (.var "out") (.var "end"))
            (CExpr.binary .add (.lit 257 .i32 .none .dec none)
              (CExpr.paren (CExpr.binary .sub (.var "end") (.var "out"))))
            (CExpr.binary .sub (.lit 257 .i32 .none .dec none)
              (CExpr.paren (CExpr.binary .sub (.var "out") (.var "end"))))))) K := by
  have hout_b := hm.hout_bounds
  have hout0 := ctx.hout0
  have houtCap_eq := ctx.outCap_eq
  have hbeg_le := ctx.begPos_le_outOff0
  have hout_lt63 : (ctx.outCap : Int) < 2 ^ 63 := by
    rcases hm.hout_buf with ⟨blk, _, _, _, _⟩
    have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := int64_ofNat_toInt (by omega)
  have hend_64 : (Int64.ofNat (ctx.outCap - 257)).toInt = (ctx.outCap - 257 : Nat) :=
    int64_ofNat_toInt (by omega)
  vc_unfold
  simp only [InffastRegs.lookup_out, hm.hrv_out]
  vc_unfold
  simp only [InffastRegs.lookup_end, hm.hrv_end]
  vc_unfold
  rw [vcBinary_ptr_ptr_lt]
  simp only [Sem.applyBinary, isPtr_ptr, Bool.true_or, ↓reduceIte]
  rw [hm.hout_buf.evalPtrCmp_lt (p1 := outPos) (p2 := ctx.outCap - 257)
    (by rw [houtPos_64]) (by rw [hend_64]) (by omega) (by omega)]
  by_cases hlt : outPos < ctx.outCap - 257
  · simp only [hlt, decide_true, ↓reduceIte, Option.map_some, vcBranch_int]
    refine ⟨hmv_out, hmv_end, fun _ => ?_, fun h => absurd h (by decide)⟩
    simp only [vcExprR_var_mk,
      vcVarCont_some, InffastRegs.lookup_end, hm.hrv_end, InffastRegs.lookup_out, hm.hrv_out,
      isScalarPlaceTy_ptr, CTy.decay, val_ptr_ne_undef, not_false_eq_true, List.not_mem_nil,
      true_and]
    have hdiff := hm.hout_buf.evalPtrDiff (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
      (el := .int .u8) (p1 := ctx.outCap - 257) (p2 := outPos)
      (by rw [hend_64]) (by rw [houtPos_64]) (by omega) (by omega) rfl
    rw [vcBinary_ptr_ptr_sub]
    simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self,
      ↓reduceIte]
    rw [hdiff]
    dsimp only [Option.map_some]
    rw [vcBinary_add_i32_i64]
    have hd : (BitVec.ofInt IntKind.i64.bits ((ctx.outCap - 257 : Nat) - outPos)).toInt =
        (ctx.outCap - 257 : Nat) - outPos :=
      int64_ofInt_toInt (by omega) (by omega)
    have hd_64 : (BitVec.ofInt 64 ((ctx.outCap - 257 : Nat) - outPos)).toInt =
        (ctx.outCap - 257 : Nat) - outPos := hd
    have h257 : (BitVec.ofInt IntKind.i32.bits 257).toInt = 257 := rfl
    have h257_64 : (BitVec.ofInt 64 257).toInt = 257 := rfl
    have hr2 : (BitVec.ofInt 64 ((ctx.outCap - outPos : Nat) : Int)).toInt = ((ctx.outCap - outPos : Nat) : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [h257, hd]
    have hbv : BitVec.ofInt 64 257 + BitVec.ofInt 64 ((ctx.outCap - 257 : Nat) - outPos) =
        BitVec.ofInt 64 ((ctx.outCap - outPos : Nat) : Int) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_add, h257_64, hd_64, hr2, int64_bmod_eq _ (by omega) (by omega)]
      omega
    refine ⟨?_, ?_⟩
    · rw [h257_64, hd_64]
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rw [hbv, vcCast_i64_u32 _ (ctx.outCap - outPos) hr2]
      exact hk
  · simp only [hlt, decide_false, Option.map_some, vcBranch_int]
    refine ⟨hmv_out, hmv_end, fun h => absurd h (by decide), fun _ => ?_⟩
    simp only [vcExprR_var_mk,
      vcVarCont_some, InffastRegs.lookup_out, hm.hrv_out, InffastRegs.lookup_end, hm.hrv_end,
      isScalarPlaceTy_ptr, CTy.decay, val_ptr_ne_undef, not_false_eq_true, List.not_mem_nil,
      true_and]
    have hdiff := hm.hout_buf.evalPtrDiff (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
      (el := .int .u8) (p1 := outPos) (p2 := ctx.outCap - 257)
      (by rw [houtPos_64]) (by rw [hend_64]) (by omega) (by omega) rfl
    rw [vcBinary_ptr_ptr_sub]
    simp only [Sem.applyBinary, isPtr_ptr, CTy.unqual, Bool.true_or, Bool.and_self,
      ↓reduceIte]
    rw [hdiff]
    dsimp only [Option.map_some]
    rw [vcBinary_sub_i32_i64]
    have hd : (BitVec.ofInt IntKind.i64.bits (outPos - (ctx.outCap - 257 : Nat))).toInt =
        outPos - (ctx.outCap - 257 : Nat) :=
      int64_ofInt_toInt (by omega) (by omega)
    have hd_64 : (BitVec.ofInt 64 (outPos - (ctx.outCap - 257 : Nat))).toInt =
        outPos - (ctx.outCap - 257 : Nat) := hd
    have h257 : (BitVec.ofInt IntKind.i32.bits 257).toInt = 257 := rfl
    have h257_64 : (BitVec.ofInt 64 257).toInt = 257 := rfl
    have hr2 : (BitVec.ofInt 64 ((ctx.outCap - outPos : Nat) : Int)).toInt = ((ctx.outCap - outPos : Nat) : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [h257, hd]
    have hbv : BitVec.ofInt 64 257 - BitVec.ofInt 64 (outPos - (ctx.outCap - 257 : Nat)) =
        BitVec.ofInt 64 ((ctx.outCap - outPos : Nat) : Int) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, h257_64, hd_64, hr2, int64_bmod_eq _ (by omega) (by omega)]
      omega
    refine ⟨?_, ?_⟩
    · rw [h257_64, hd_64]
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rw [hbv, vcCast_i64_u32 _ (ctx.outCap - outPos) hr2]
      exact hk

theorem inflate_fast_leave_vc {ctx : InffastCtx} {rv : InffastRegs} {m : Mem} {os : OSState}
    {inPos outPos bits hold mode : Nat} {strmVals stateVals : FieldVals}
    {contracts : ContractEnv} {k : ContPost}
    (hm : InffastMut ctx rv m os inPos outPos bits hold mode strmVals stateVals true false)
    (hk : ∀ m' os',
      InflateFastLocalPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mInit ctx.osInit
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
  have hhold'_lt : hold' < 2 ^ 64 := by
    have hpow : 2 ^ bits' ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : hold' < 2 ^ bits' := Nat.mod_lt hold (Nat.pow_pos (by omega))
    omega
  have hsz_u8 : max 1 (sizeofTy ctx.prog.tags (.const_ (.int .u8))) = 1 := by
    rw [sizeofTy_const, sizeofTy_int]; rfl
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
    (int64_ofNat_toInt (by omega))
    (by omega)
    (by omega)
    (by rw [CTy.unqual]; rfl)
  rw [vcBinary_ptr_sub_int]
  dsimp only [Sem.applyBinary, u8ConstPtrTy, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hin_sub' : Sem.evalPtrAdd zlibPointerConfig ctx.prog.tags m (.ptr ctx.ib (Int64.ofNat inPos))
      (.const_ (.int .u8)) (-(BitVec.ofNat IntKind.u32.bits len').toNat : Int) =
      some (.ptr ctx.ib (Int64.ofNat inPos')) := by
    rw [hln_32]
    have hof : Int64.ofInt ((Int64.ofNat inPos).toInt - (len' : Int)) = Int64.ofNat inPos' := by
      apply int64_eq_of_toInt_eq
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by
        rcases hm.hin_buf with ⟨blk_i, _, _, _, _⟩
        have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega),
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
  have hsub1_bv : BitVec.ofNat IntKind.u32.bits (2 ^ bits') - BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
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
  have hpow64 : 2 ^ bits' < 2 ^ 64 := Nat.lt_trans hpow (by decide)
  have hand_bv : BitVec.ofNat IntKind.u64.bits hold &&& BitVec.ofInt IntKind.u64.bits ↑(BitVec.ofNat IntKind.u32.bits (2 ^ bits' - 1)).toNat =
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
  -- Now construct hm4 : InffastMut at rv4, m, inPos', outPos, bits', hold'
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
  -- [49] strm->next_in = in;
  have hstrm4 := hm4.hstrm
  have hstate4 := hm4.hstate
  have hrv4_strm : rv4.toEnv.lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := by
    rw [InffastRegs.lookup_strm]; dsimp [rv4]; rw [hm.hrv_strm]
  have hrv4_state : rv4.toEnv.lookup "state" = some (.ptr ctx.stBid 0, infStatePtrTy) := by
    rw [InffastRegs.lookup_state]; dsimp [rv4]; rw [hm.hrv_state]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_arrow_write
  vc_unfold_to_loop
  simp only [InffastRegs.lookup_in]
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
  simp only [InffastRegs.lookup_out, hm.hrv_out]
  vc_unfold_to_loop
  change vcAssignPlaceFinish _ _ _ _ _ _ _ _ _ _ _ _
  vc_arrow_write
  vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun m2 _ hstrm2 hmut2 => ?_⟩
  have hm6 := hm5.of_writeStrm (fld := "next_out") rfl (by decide) (Or.inr (by decide)) hstrm2 hmut2 hm5.hmsg_ok.1
  clear hstrm1
  rw [← hm.hrv_out]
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
  clear hstrm3 hstate4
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
  have hm9 := hm8.of_writeState (fld := "hold") rfl (by decide) (Or.inr (by decide)) hstate5 hmut5 hm8.hmode hm8.hmsg_ok hm8.hstate_mode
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
  have hm10 := hm9.of_writeState (fld := "bits") rfl (by decide) (Or.inr (by decide)) hstate6 hmut6 hm9.hmode hm9.hmsg_ok hm9.hstate_mode
  -- [55] return;
  vc_unfold
  have hcast32 : ∀ bv : BitVec 32, Sem.ofIntCast IntKind.u32 (valIntNum IntKind.u32 bv) = .int .u32 bv := by
    intro bv; simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  refine hk m6 os (hm10.to_post hbits'_lt8 ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (try simp only [FieldVals.set, hcast32]) <;> rfl

end Zlib.Proof

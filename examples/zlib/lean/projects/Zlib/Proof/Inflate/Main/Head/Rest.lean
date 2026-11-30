import Zlib.Proof.Inflate.Main.Head.Basic
import Zlib.Proof.Inflate.Main.MsgLit

/-!
# `Zlib.Proof.InflateMainHeadRest` — HEAD after `NEEDBITS(16)`

* `vc_head_done`: `if (state->head != Z_NULL) state->head->done = -1;` with `head = NULL` (G12):
  the test reads `state->head`, compares `NULL != 0` (false), falls through.
* `hdr_bad_brk`: generic `strm->msg = "..."; state->mode = BAD; break;` exit of any header mode
  (re-establishes `IfLoopInvL`; measure drops to 0).
* `head_consumed`: after `NEEDBITS(16)` at HEAD, input has been consumed (ghost `noInput`).
* `headRestVC_of`: `HeadRestVC` from the gzip-arm obligation `HeadGzipVC` and the zlib-part
  obligation `HeadZlibVC`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

theorem IfStateAt.rd_head {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))) = some sf.head :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)))))))))))

/-! ## 1. `if (state->head != Z_NULL) state->head->done = -1;` -/

theorem vc_head_done {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .null) (hk : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ifHeadDone := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ifHeadDone
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) = some .null := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_null_zero_ne]
  split
  · unfold vcBranch vcTruthy
    exact ⟨fun h => absurd rfl h, fun _ => hk⟩
  · rename_i hnp; exact absurd (by decide) hnp

/-! ## 2. Generic BAD exit of a header mode -/

/-! Local copy of `vc_bad_msg` (Macros) that also exports the frame of the three steps. -/
theorem allocAt_roExt_h (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- `strm->msg = (z_const char *)str; state->mode = BAD; break;`.  Exports the freshness of the
literal's block (needed for the gz-side `GzStrmMsgSafe`: `msg'` is the old `msg` or a block that
did not exist at call entry). -/
theorem vc_bad_msg_fr {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      CString s'.mem (.ptr bid 0) →
      (∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = s.mem.blocks b) →
      (IfTotals ctx s.mem → IfTotals ctx s'.mem) →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
        .breakStmt ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  try dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := allocAt_roExt_h m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  try dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  obtain ⟨sblk1, hsb1, hsp1, h0, hsize, hal1⟩ := hc1.strm_bounds
  have hsz := sblk1.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [inBounds_iff, ho48, hsz_p]; omega
  have hal48 : Mem.isAligned sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_p]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho48]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m2, hwr_msg, hrd_msg, hmut_msg⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 48 := by rw [ho48]; omega
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (by omega) (by omega) (Or.inl (by omega))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  try dsimp only
  have hlu_bad_r : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some ((M_BAD : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode hc2 hlu_bad_r hlu_bad_s hlu_bad_g henum_bad (by decide)
    (fun s3 hc3 hos3 hblk3 => ?_)
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hbid_m : m.blocks bid = none := m.fresh bid hle
  have hbid_in : ctx.mIn.blocks bid = none :=
    ctx.mIn.fresh bid (Nat.le_trans hc.frame.next_le hle)
  obtain ⟨stblk0, hstb0, _⟩ := hc.base.st_meta
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  have hbid_st : bid ≠ ctx.iw.stBid := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.iw.stBid = none at hbid_m
    rw [hbid_m] at hstb0; cases hstb0
  have hbid_sb : bid ≠ ctx.sb := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.sb = none at hbid_m
    rw [hbid_m] at hsb0; cases hsb0
  have hm3_bid : m3.blocks bid = m2.blocks bid := hblk3 bid hbid_st
  have hm2_bid : m2.blocks bid = m1.blocks bid := hmut_msg.2.1 bid hbid_sb
  have hrd_msg3 : readField? ctx.prog.tags m3 ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hblk3 _ ctx.sb_ne_st
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb3]
    rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq]
    exact hrd_msg
  have hb3 : m3.blocks bid = some ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
      fun i => .byte ((str.toUTF8[i]?).getD 0), hsz_str, by decide, Nat.mod_one _⟩ := by
    rw [hm3_bid, hm2_bid]; exact allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨len, hlen⟩ := ifl_strlen_of_zero hb3 (fun i _ => ⟨_, rfl⟩)
    ⟨str.utf8ByteSize, Nat.lt_succ_self _, by simp⟩
  exact hk_brk _ bid hc3 hos3 rfl rfl hbid_m hbid_in hrd_msg3
    ⟨_, hb3, rfl, rfl⟩ ⟨bid, 0, len, rfl, hlen⟩
    (fun b hs hst hsb => by
      rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
      dsimp only
      rw [hblk3 b hst, hmut_msg.2.1 b hsb]
      exact hro1.2.1 b (mem_lt_nextBlock hb))
    (fun ht => hd_tot_ne_st ((ht.of_roExt hro1 (by rw [hsb0]; rfl)).of_mut hmut_msg
      (Or.inr ⟨Or.inr (by omega), Or.inr (by omega)⟩) ⟨sblk1, hsb1, h0, hsize⟩) hblk3)



/-- G29b at a `BAD` exit: the facts `vc_bad_msg_fr` / `dx_vc_bad_msg_fr` export give the C-string
half of `IfMsgStrE` (the new `msg` is a fresh read-only global C string). -/
theorem hd_msgStr_bad {ctx : IfCtx} {m : Mem} {bid : BlockId}
    (hrd : readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblk : ∃ blk, m.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (hcs : CString m (.ptr bid 0)) :
    ∀ b, readField? ctx.prog.tags m ctx.strm "z_stream_s" "msg" = some (.ptr b 0) →
      ctx.mIn.blocks b = none →
      ∃ blk, m.blocks b = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ CString m (.ptr b 0) := by
  intro b hrd' _
  rw [hrd] at hrd'
  cases hrd'
  obtain ⟨blk, h1, h2, h3⟩ := hblk
  exact ⟨blk, h1, h2, h3, hcs⟩

/-- After `strm->msg = "..."; state->mode = BAD; break;` (the facts `vc_bad_msg` exports), the
corrected loop invariant holds and the measure drops to `0`. -/
theorem hdr_bad_brk {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} {bid : BlockId} (hstep : IfInvStep ctx)
    (hws : sf.wsize.toNat = ctx.wsize0)
    (hc : IfCore ctx rv sf sv s)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw)
    (hnt : ifTerminal sf.mode.toNat = false)
    (hhead : sf.head = ctx.head0) (hho : IfHeadOk ctx s.mem)
    (hfr : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
      s'.mem.blocks b = s.mem.blocks b)
    (hcons : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ < ctx.availIn0)
    (hc' : IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s')
    (hin : ctx.mIn.blocks bid = none)
    (hrd : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblk : ∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (htot : IfTotals ctx s'.mem) (hou : IfOutUnch ctx rv s.mem) (hcs : CString s'.mem (.ptr bid 0)) :
    ifMeas ctx s' < ifMeas ctx s ∧ IfLoopInvL ctx (ifMeas ctx s') s' := by
  have hmeas : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  have hmeas' : ifMeas ctx s' = ifMeasOf M_BAD rv.left rv.have_ rv.bits := by
    rw [ifMeas_eq hc' (by rw [hc'.state_at.hd_readNat_mode])]; rfl
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    hstep s.mem s'.mem s.os s'.os sf _ hinv hc.state_at hc'.state_at
      ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, Or.inl rfl,
        fun h => absurd h (by dsimp only; decide), by dsimp only; decide⟩ hc.base hc'.base hc.frame hc'.frame
  refine ⟨?_, IfLoopInvL.mk' hc' hinv' ⟨?_, ?_⟩ (IfMsgOk.of_fresh hrd hin hblk) rfl
    (fun h => absurd rfl h) hhead
    (hho.congr (fun b hb hs => hfr b hs (ctx.headBlk_ne_st hb) (ctx.headBlk_ne_sb hb)) htot)
    (by dsimp only; decide) (fun h => absurd h (by dsimp only; decide))
    ⟨⟨fun _ => by dsimp only; decide, IfOutUnch.of_oth hou id (fun b hs h1 h2 => hfr b hs h2 h1),
      by obtain ⟨blk, hb, hk, hp⟩ := hblk; exact IfMsgC.of_lit hrd hin hb hk hp hcs, hhead⟩, hws, htot⟩⟩
  · rw [hmeas, hmeas']
    exact ifMeasOf_lt_of_terminal hnt (by decide)
  · intro hm0 hb0 hhv
    exact absurd hhv (Nat.ne_of_lt (hcons hm0 hb0))
  · intro _
    exact Or.inr (Or.inr (Or.inr rfl))

/-- After `NEEDBITS(16)` at HEAD, input has been consumed whenever the call started at HEAD with
`bits = 0`. -/
theorem head_consumed {ctx : IfCtx} {rv rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (he : HeadEntry ctx rv sf sv s) (hlo : 16 ≤ rv2.bits) (hag : NbAgree rv rv2) :
    ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv2.have_ + 2 ≤ ctx.availIn0 := by
  intro hm0 hb0
  obtain ⟨hb, _, _⟩ := he.ghost.noInput hm0 hb0 he.headIn
  have h9 := hag.2.2.2.2.2.2.2.2
  have := he.headIn
  omega

/-! ## 3. `HeadRestVC` from the gzip-arm and zlib-part obligations -/

/-- Obligation: the gzip-magic `if` (`(wrap & 2) && hold == 0x8b1f`), given that falling through
is fine (`k.normal s2`). -/
def HeadGzipVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s2 : SymState) (k : ContPost) (n : Nat),
    HeadEntry ctx rv sf sv s → n = ifMeas ctx s → sf.wrap ≠ 0 →
    IfCore ctx rv2 sf sv s2 → 16 ≤ rv2.bits → rv2.bits ≤ max rv.bits 23 → NbAgree rv rv2 →
    s2.mem = s.mem → s2.os = s.os → IfCaseK ctx n k → k.normal s2 →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2 ifHeadGzip

/-- Obligation: `if (state->head != Z_NULL) state->head->done = -1;` (both arms). -/
def HeadDoneVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s2 : SymState) (k : ContPost),
    IfCore ctx rv2 sf sv s2 → sf.head = ctx.head0 → IfHeadOk ctx s2.mem →
    InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw → IfMsgOk ctx s2.mem →
    (∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2 ifHeadDone

/-- The `head == NULL` instance of `HeadDoneVC`'s body. -/
theorem headDone_null {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals} {s2 : SymState} {k : ContPost}
    (hc : IfCore ctx rv2 sf sv s2) (hh : sf.head = .null) (hho : IfHeadOk ctx s2.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw)
    (hmsg : IfMsgOk ctx s2.mem)
    (hk : ∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2 ifHeadDone :=
  vc_head_done hc hh (hk s2 hc hho hinv hmsg (HdOutFr.refl _ _))

/-- Obligation: the zlib-header part (items 5..16). -/
def HeadZlibVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s2 : SymState) (k : ContPost)
    (n : Nat) (rest : List AnnStmt),
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) →
    HeadEntry ctx rv sf sv s → n = ifMeas ctx s → sf.wrap ≠ 0 →
    IfCore ctx rv2 sf sv s2 → 16 ≤ rv2.bits → rv2.bits ≤ max rv.bits 23 → NbAgree rv rv2 →
    InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw → IfMsgOk ctx s2.mem →
    IfHeadOk ctx s2.mem → HdOutFr ctx s.mem s2.mem → IfCaseK ctx n k →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (ifHeadZlib ++ rest)

theorem headRestVC_of {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hgz : HeadGzipVC ctx strict contracts) (hdone : HeadDoneVC ctx strict contracts)
    (hzl : HeadZlibVC ctx strict contracts) :
    HeadRestVC ctx strict contracts := by
  intro rv rv2 sf sv s s2 k n rest hrest he hn hw hc2 hlo hhi hag hmem hos hK
  refine if_seq1 (fun s' => s' = s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (hgz rv rv2 sf sv s s2 _ n he hn hw hc2 hlo hhi hag hmem hos ⟨hK.brk, hK.leave⟩ rfl) ?_
  intro s' hs'; rw [hs']
  refine if_seq1 (fun s3 => IfCore ctx rv2 sf sv s3 ∧ IfHeadOk ctx s3.mem ∧
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw ∧ IfMsgOk ctx s3.mem ∧
      HdOutFr ctx s2.mem s3.mem)
    (fun _ => rfl) (fun lbl => hrest lbl)
    (hdone rv2 sf sv s2 _ hc2 he.headC (by rw [hmem]; exact he.headOk) (by rw [hmem]; exact he.inv)
      (by rw [hmem]; exact he.msg) (fun s3 a b c d e => ⟨a, b, c, d, e⟩)) ?_
  rintro s3 ⟨hc3, hho3, hinv3, hmsg3, hfo3⟩
  exact hzl rv rv2 sf sv s s3 k n rest hrest he hn hw hc3 hlo hhi hag hinv3 hmsg3 hho3
    ((HdOutFr.of_eq hmem).trans hfo3) hK

end Zlib.Proof.InflateMain

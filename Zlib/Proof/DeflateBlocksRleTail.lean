import Zlib.Proof.DeflateBlocksRleVC

/-!
# `deflate_rle` tail (`Zlib.Proof.DeflateBlocksRleTail`)

The tail of `deflate_rle` is syntactically the tail of `deflate_huff`; the huff tail VC and glue are
replayed for the `deflate_rle` register file.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Narrowed semantic obligation of the tail: after `insert = 0`, the `FLUSH_BLOCK` obligations for
both sites (for any continuation accepting the corresponding block post), and the `block_done` post
when `sym_next == 0`. -/
def RleTailGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    HuffBreakState prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    ∃ sblk, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 0) →
      (valIntNum .i32 flush = 4 → ∀ K' : ContPost,
        (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
        (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          rv m3 os3 → K'.onReturn rv m3 os3) →
        FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 1) ∧
      (valIntNum .i32 flush ≠ 4 → ∃ sn, readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
        (sn ≠ 0 → ∀ K' : ContPost,
          (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            (.int .u32 1) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
          (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            rv m3 os3 → K'.onReturn rv m3 os3) →
          FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 0) ∧
        (sn = 0 → dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 1) m' os))

theorem rleTailVC_of_glue {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : RleTailGlue prog gEnv m0 os0) :
    RleTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, hsb, hrw, hsz, hal, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  rw [huffTail_shape, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign0_u32 (fld := "insert") (off := 5932) hs_r
    (fl_state_fb h (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (hfin hf4 _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR _ _ _ hp
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR _ _ _ (hsn0 rfl)
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (hsn1 hz _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR _ _ _ hp
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega


/-- Narrowed obligation for the `flush == Z_FINISH` tail site (`FLUSH_BLOCK(s, 1)`; `sym_next` may be 0
here, so the flush is not a `DeflateBlockStep`). -/
def RleFinishObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    (∀ x, x ≠ "bflush" → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem rleTailGlue_of_finish {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hF : RleFinishObl prog gEnv m0 os0) :
    RleTailGlue prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  obtain ⟨hos, _, hregs, stBid', flush', sb, soff, hl1', hl2', hpre2, hcomp, hlk0, hstrm0, hai0, hfl0⟩ := hbrk
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpre2 hcomp hlk0 hstrm0 hai0
  subst hos
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _, _, _, _, _, _,
    hsbq, _⟩, _⟩, _⟩ := hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have es0 := hstrm0.symm.trans hinvq.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es0
  obtain ⟨rfl, rfl⟩ := es0
  have hsbne : sb ≠ dwq.stBid := by
    intro e; subst e; exact hsbq (by simp [DeflateWitness.ownedList])
  obtain ⟨sblk, hsb, hk0, hrw, hsz, _⟩ := hinvq.1.2.1
  have hba : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb (DeflateStateInvCore.to_structAt_empty h hinvq.1).toTypedCell
  refine ⟨sblk, hsb, hrw, hsz, hba, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := insert0_step_and_pre2 h hpre2 hbm hrd
  have hcomp' := blockPostComposes_step hcomp hpre2 hstep1
  have hlk' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
    unfold readNatField? at hlk0 ⊢; rw [hrf' _ (by decide)]; exact hlk0
  have hai' : ∀ sb' soff', readField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m' (.ptr sb' soff') "z_stream_s" "avail_in" = some 0 := by
    intro sb' soff' h'
    have e := ((hrf' "strm" (by decide)).symm.trans h').symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [readNatField?_congr_block _ (hun' sb' hsbne)]; exact hai0
  have hfl0' : flush.toInt ≠ 0 := hfl0
  refine ⟨fun hf4 K' hKn hKr => hF s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2' hcomp' hlk' hai' hf4 K'
    hKn hKr, fun hf4 => ?_⟩
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsn' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "sym_next" = some snS := by
    unfold readNatField? at rsn ⊢; rw [hrf' _ (by decide)]; exact rsn
  refine ⟨snS, hsn', fun hsn0 K' hKn hKr => ?_, fun hz => ?_⟩
  · have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
    have hpre2'' := hpre2'
    obtain ⟨_, stB, fl, hargsX, hx⟩ := hpre2''
    have eB : stB = dwq.stBid := by
      have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
    subst eB
    refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hpre2'.1 hsn' (by omega) ⟨hx.1, hx.2.2.2.2⟩
      (fun m3 hstep hpre3 hlk hsn3 => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
      (fun _ _ _ hl => absurd hl (by decide))
    · exact hKn m3 s0.os (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre2') hpre2'.1 hsn' hlk' hai' hfl0' hf4)


/-- Remaining narrowed obligation: the `flush == Z_FINISH` site when nothing is buffered
(`sym_next = 0`), where `FLUSH_BLOCK(s, 1)` is not a `DeflateBlockStep`. -/
def RleFinishEmptyObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0 stBid flush → s0.stack = [] →
    (∀ x, x ≠ "bflush" → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem rleFinishObl_of_empty {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hE : RleFinishEmptyObl prog gEnv m0 os0) :
    RleFinishObl prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hz : snS = 0
  · subst hz
    exact hE s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai rsn hf4 K' hKn hKr
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine dbN2_flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn (by omega) ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))


theorem rleFinishEmptyObl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    RleFinishEmptyObl prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hsn0 hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine dbN2_flushBlockObl_of_fastPreW h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inl rfl)
      (blockPost_refl_of_stepW (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zeroW hstep hai) hfin3.2.2 hf4')))



theorem rleTailVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    RleTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm :=
  rleTailVC_of_glue h userExt ffw ftfb ffp flm
    (rleTailGlue_of_finish h (rleFinishObl_of_empty h (rleFinishEmptyObl_holds h)))

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation
and the narrowed loop-body obligation `RleBodyVC`. -/
noncomputable def deflateRleSpec_closed2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hB : RleBodyVC prog gEnv m0 os0 userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed h userExt ffw ftfb scanInv scanMeas hB
    (rleTailVC_holds h userExt ffw ftfb (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))

end Zlib.Proof

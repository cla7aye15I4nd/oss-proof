import Zlib.Proof.DeflateBlocksSlowBody
import Zlib.Proof.DeflateBlocksFastTail

/-!
# `deflate_slow`: the tail (`Zlib.Proof.DeflateBlocksSlowTail`)

`if (s->match_available) { _tr_tally_lit(s, s->window[s->strstart-1], bflush); s->match_available = 0; }`
followed by exactly the `deflate_fast` tail (`slowTailRestS = fastTailS` by `rfl`). With
`match_available = 0` the break state is a fast break state and the head bound carried by
`SlowBreakStateS` is `M11HeadClause`, so the fast tail (state-local version of F3's glue) applies.
The pending-literal case is narrowed (`SlowPendingLitVCS`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dbK3_m11_of_fhb {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hf : FastHeadBound tags m dw) :
    dbK3_M11At tags m dw.stBid := by
  obtain ⟨sblk, hsb, hk, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, f6, hmb, k1, _⟩ := hhash
  exact ⟨dw.headBid, sblk, hblk, f6, hsb, hk, hmb, k1, hf⟩


/-! ## State-local versions of the fast tail glue (M11 at the given state only) -/

def FastTailGlueM (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    HuffBreakStateS fastScratch prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    (∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      M11HeadClause prog.tags m dw) →
    ∃ sblk ss, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧ ss < 2 ^ 32 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (min ss 2))) →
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

theorem fastTailGlue_of_finishM {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hF : FastFinishOblS prog gEnv m0 os0) :
    FastTailGlueM prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk hM'
  obtain ⟨hos, _, hregs, stBid', flush', sb, soff, hl1', hl2', hpre2, hcomp, hlk0, hstrm0, hai0, hfl0, -⟩ := hbrk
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
  rcases hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q5, _⟩
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema (internalStateLayoutOK_of_init h) rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  refine ⟨sblk, ssS, hsb, hrw, hsz, hba, q5, hss32, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := insertMin_step_and_pre2 h hpre2 q5 hlk0 hM' hbm hrd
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
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3.1 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre2') hpre2'.1 hsn' hlk' hai' hfl0' hf4)


theorem fastTailVCM {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hG : FastTailGlueM prog gEnv m0 os0)
    (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hr0 : s0.regs = fastRegs0S stBid flush) (hs0 : s0.stack = [])
    (hbrk : HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2)
    (hM11 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb soff) dw →
      M11HeadClause prog.tags s2.mem dw)
    (hR : ∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTailS prog gEnv m0 os0 insInv insMeas) := by
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, ssq, hsb, hrw, hsz, hal, hssq, hss32, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk hM11
  have hok0 := internalStateLayoutOK_of_init h
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok0 rfl (by deflate_schema_field_tac) rfl hssq
  rw [show fastTailS prog gEnv m0 os0 insInv insMeas =
      fastTail0S prog gEnv m0 os0 insInv insMeas :: huffTailRest prog gEnv m0 os0 from rfl,
    huffTailRest_shapeF, vcStmtListGen_cons_mk, fastTail0_shape, vcStmtGen_expr_mk]
  refine vc_insertMin h hs_r r_ss hss32 hsb hrw hsz hal (fun m' hbm hrd => ?_)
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



theorem st_rf_i32_of_rif {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    readField? tags m (.ptr b off) stTag fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok hty hf hfty hri
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readIntField? at hri; rw [hrf] at hri; cases hri
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

def slowTail0T (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match slowTail0S prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem slowTail0_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowTail0S prog gEnv m0 os0 insInv insMeas =
      .ifStmt ((CExpr.var "s").arrow "match_available") (slowTail0T prog gEnv m0 os0 insInv insMeas) none := rfl

theorem slowTailRest_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowTailRestS prog gEnv m0 os0 insInv insMeas = fastTailS prog gEnv m0 os0 insInv insMeas := rfl

/-- Narrowed: the tail when a lazy literal is still pending (`match_available = 1`): its
`_tr_tally_lit(window[strstart-1])`, `match_available = 0`, then the fast tail. -/
def SlowPendingLitVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    SlowBreakStateS prog gEnv m0 os0 s0 s2 →
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "match_available" = some 1 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

theorem slowTailVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hP : SlowPendingLitVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    SlowTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hR
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sb, soff, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sbq, soffq, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, q4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c7, _⟩
  by_cases hm1 : maS = 1
  · exact hP K s0 _ dw.stBid flush hl1 hl2 hr0 hs0 hbrk (hm1 ▸ q4) hR
  have hm0 : maS = 0 := by omega
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hq0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := hm0 ▸ q4
  have hfp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .i32 flush] := by
    obtain ⟨⟨hbp, sPx, flx, lvx, hax, hlx, hl0x⟩, hx2⟩ := hpre
    have esp : Val.ptr dw.stBid 0 = sPx := (List.cons.inj hax).1
    subst esp
    obtain ⟨stX, flX, haX, hxX, -⟩ := hx2
    exact ⟨⟨hbp, _, flx, lvx, hax, hlx, hl0x, hq0⟩, stX, flX, haX, hxX⟩
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hq0
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
  try dsimp only
  exact fastTailVCM h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishM h (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hstk, hregs, dw.stBid, flush, sb, soff, hl1, hl2, hfp, hcomp, hlk0, hstrm0, hai0, hfl0,
      fun _ _ _ => dbK3_m11_of_fhb hinv (hext.1 _ _ dw rfl hinv).2⟩
    (fun sb' soff' dw' hst' hinv' => (hext.1 sb' soff' dw' hst' hinv').2) hR

/-- `deflate_slow` with its lazy-match loop invariant; remaining: the entry head bound (M11), the prologue,
the arms, and the pending-literal tail case. -/
noncomputable def deflateSlowSpec_closedS5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0)
    (hS1 : SlowS1VCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hP : SlowPendingLitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS3 h userExt insInv insMeas hH hS1 hA (slowTailVC_of h userExt _ _ _ _ hP)

end Zlib.Proof

import Zlib.Proof.Inflate.Main.Head.Base

/-!
# `Zlib.Proof.InflateMainHead` — the `case HEAD:` theorem of `inflate()`

Proved here: the `wrap == 0` shortcut (`mode = TYPEDO; break;`, rank 3 → 1), `NEEDBITS(16)`
(its `PULLBYTE` exit establishes `IfLeavePost`), and the assembly `vc_head_case`.  The part after
`NEEDBITS(16)` (gzip-magic arm, `head->done`, zlib checks) is the explicit hypothesis
`HeadRestVC`, discharged in `InflateMainHeadRest`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

/-! ## 1. Field reads from the flat state table -/

theorem IfStateAt.rd_mode {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 8) (.int .u32) = some (.int .u32 sf.mode) :=
  h _ (List.Mem.tail _ (List.Mem.head _))

theorem IfStateAt.rd_wrap {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 16) (.int .i32) = some (.int .i32 sf.wrap) :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

theorem IfStateAt.rd_wbits {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 68) (.int .u32) = some (.int .u32 sf.wbits) :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))

theorem IfStateAt.hd_readNat_mode {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readNatField? ctx.prog.tags m ctx.st "inflate_state" "mode" = some sf.mode.toNat := by
  have h1 : readField? ctx.prog.tags m ctx.st "inflate_state" "mode" = some (.int .u32 sf.mode) :=
    (readField?_state_eq (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩)).trans
      (by simpa [Sem.readVal, CTy.unqual] using h.rd_mode)
  unfold readNatField?; rw [h1]; rfl

theorem IfStateAt.readNat_wbits {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readNatField? ctx.prog.tags m ctx.st "inflate_state" "wbits" = some sf.wbits.toNat := by
  have h1 : readField? ctx.prog.tags m ctx.st "inflate_state" "wbits" = some (.int .u32 sf.wbits) :=
    (readField?_state_eq (fd := ⟨"wbits", 68, .int .u32, 4, 4⟩)).trans h.rd_wbits
  unfold readNatField?; rw [h1]; rfl

theorem IfStateAt.readInt_wrap {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readIntField? ctx.prog.tags m ctx.st "inflate_state" "wrap" = some sf.wrap.toInt := by
  have h1 : readField? ctx.prog.tags m ctx.st "inflate_state" "wrap" = some (.int .i32 sf.wrap) :=
    (readField?_state_eq (fd := ⟨"wrap", 16, .int .i32, 4, 4⟩)).trans h.rd_wrap
  unfold readIntField?; rw [h1]; rfl

/-- `wrap = 0 → 8 ≤ wbits` from `InflateStateInv`. -/
theorem wbits_ge8_of_wrap0 {ctx : IfCtx} {m : Mem} {sf : IfFields}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) (h : IfStateAt ctx m sf)
    (hw : sf.wrap = 0) : 8 ≤ sf.wbits.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩ := hinv
  obtain ⟨_, wbits, _, _, _, wrap, _, _, _, hwb, _, _, _, hwr, _, _, _, _, _, hw0, _⟩ := hwin
  have e1 : wbits = sf.wbits.toNat := by
    have := h.readNat_wbits; unfold IfCtx.st at this; rw [hwb] at this; exact Option.some.inj this
  have e2 : wrap = sf.wrap.toInt := by
    have := h.readInt_wrap; unfold IfCtx.st at this; rw [hwr] at this; exact Option.some.inj this
  rw [← e1]; apply hw0; rw [e2, hw]; rfl

/-! ## 2. Small transfer lemmas -/

theorem IfMsgOk.congr_ne_st {ctx : IfCtx} {m m' : Mem} (h : IfMsgOk ctx m)
    (heq : ∀ b, b ≠ ctx.iw.stBid → m'.blocks b = m.blocks b) : IfMsgOk ctx m' := by
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := h msg0 h0
  have hsb : m'.blocks ctx.sb = m.blocks ctx.sb := heq _ ctx.sb_ne_st
  refine ⟨msg', (readField?_congr_block _ hsb).trans hrd, ?_⟩
  rcases hor with h1 | ⟨b, blk, h1, h2, h3, h4, h5⟩
  · exact Or.inl h1
  · refine Or.inr ⟨b, blk, h1, h2, ?_, h4, h5⟩
    have hne : b ≠ ctx.iw.stBid := by
      intro hb; subst hb
      obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
      rw [h2] at hstb0; cases hstb0
    rw [heq b hne]; exact h3

theorem baseEnv_lookup_none' (ctx : IfCtx) (name : String) (hne : name ≠ "order")
    (hg : ctx.gEnv.lookup name = none) : ctx.baseEnv.lookup name = none := by
  simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
  rw [lookup_cons_ne _ hne]
  exact hg

theorem cmpOrd_eq_true_iff {a b : Int} : Sem.cmpOrd .eq a b = true ↔ a = b := by
  simp [Sem.cmpOrd]

/-! ## 3. `if (state->wrap == 0) { state->mode = TYPEDO; break; }` -/

theorem vc_head_wrap0 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (h0 : sf.wrap = 0 → ∀ s',
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_TYPEDO } sv s' → s'.os = s.os →
      (∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) → k.onBreak s')
    (h1 : sf.wrap ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      ifHeadWrap0 := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ifHeadWrap0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [h16, hc.state_at.rd_wrap]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32 sf.wrap (BitVec.ofInt IntKind.i32.bits 0)]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  have hz : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  rw [hz]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hw : sf.wrap = 0 := by
      split at hne
      · rename_i hcm; exact BitVec.eq_of_toInt_eq ((cmpOrd_eq_true_iff.mp hcm).trans rfl)
      · exact absurd rfl hne
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    have hlu_g : ctx.baseEnv.lookup "TYPEDO" = none :=
      baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "TYPEDO" (by decide))
    have henum : Sem.enumConst? ctx.prog.tags "TYPEDO" = some ((M_TYPEDO : Nat) : Int) := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_TYPEDO
    refine vc_set_mode hc rfl rfl hlu_g henum (by decide) (fun s2 hc2 hos2 hblk2 => ?_)
    rcases s2 with ⟨regs2, stk2, m2, os2⟩
    have hr2 : regs2 = mkIfRegs ctx rv := hc2.regs_eq
    have hs2 : stk2 = ctx.stkEnv := hc2.stack_eq
    subst hr2 hs2
    dsimp only at hos2 hblk2 ⊢
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx rv, ctx.stkEnv, m2, os2⟩) rfl rfl]
    exact h0 hw _ hc2 hos2 hblk2
  · have hw : sf.wrap ≠ 0 := by
      split at heq
      · exact absurd (by decide) heq
      · rename_i hcm; intro h0; apply hcm; exact cmpOrd_eq_true_iff.mpr (by rw [h0]; rfl)
    exact h1 hw

/-! ## 4. `PULLBYTE` exit of `NEEDBITS(n)` at HEAD -/

theorem head_leave_of_pull {ctx : IfCtx} {rv rv' : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} (he : HeadEntry ctx rv sf sv s) (hc' : IfCore ctx rv' sf sv s')
    (h0 : rv'.have_ = 0) (hag : NbAgree rv rv') (hmem : s'.mem = s.mem) :
    IfLeavePostG ctx s' := by
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
  have hret : rv'.ret = .int .i32 0 := a1.trans he.ret0
  refine ⟨rv', sf, sv, hc', hmem ▸ he.inv, ⟨?_, ?_⟩, hmem ▸ he.msg, ?_, ?_,
    ⟨⟨fun hne => absurd (by rw [a7, a5]; exact he.lout) hne, (HdOutFr.of_eq hmem).ou he.ou a7,
      (HdOutFr.of_eq hmem).mc he.mc, he.headC⟩, he.ws, hd_tot_of_eq he.headOk.2 hmem⟩⟩
  · intro hm0 hb0 hhv
    have hA : ctx.availIn0 = 0 := by rw [← hhv, h0]
    have hhv0 : rv.have_ = ctx.availIn0 := he.headIn
    obtain ⟨hb, hl, hmo⟩ := he.ghost.noInput hm0 hb0 hhv0
    exact ⟨by omega, hl, hmo⟩
  · intro hlt
    exact he.ghost.outReset (by rw [← a5]; exact hlt)
  · exact ⟨0, hret, fun _ => Or.inl h0, Or.inl rfl⟩
  · intro r hr h1 _ _
    rw [hret] at hr; cases hr; exact absurd h1 (by decide)

theorem IfCtx.headBlk_ne_st (ctx : IfCtx) {b : BlockId}
    (hb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b) : b ≠ ctx.iw.stBid :=
  fun h => (ctx.hheadBlks b hb).2.2.1 (h ▸ ctx.st_mem_owned)

theorem IfCtx.headBlk_ne_sb (ctx : IfCtx) {b : BlockId}
    (hb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b) : b ≠ ctx.sb :=
  (ctx.hheadBlks b hb).2.1

/-! ## 5. The `TYPEDO` break of the `wrap == 0` shortcut -/

theorem head_wrap0_brk {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} (hstep : IfInvStep ctx) (he : HeadEntry ctx rv sf sv s) (hw : sf.wrap = 0)
    (hc' : IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_TYPEDO } sv s')
    (hblk : ∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) :
    ifMeas ctx s' < ifMeas ctx s ∧ IfLoopInvL ctx (ifMeas ctx s') s' := by
  have hc := he.core
  have hmode0 : sf.mode.toNat = M_HEAD := he.mode
  have hmeas : ifMeas ctx s = ifMeasOf M_HEAD rv.left rv.have_ rv.bits := by
    rw [ifMeas_eq hc (by rw [hc.state_at.hd_readNat_mode]), hmode0]
  have hmeas' : ifMeas ctx s' = ifMeasOf M_TYPEDO rv.left rv.have_ rv.bits := by
    rw [ifMeas_eq hc' (by rw [hc'.state_at.hd_readNat_mode])]; rfl
  have hw8 : 8 ≤ sf.wbits.toNat := wbits_ge8_of_wrap0 he.inv hc.state_at hw
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    hstep s.mem s'.mem s.os s'.os sf _ he.inv hc.state_at hc'.state_at
      ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, Or.inl rfl,
        fun _ => hw8, by dsimp only; decide⟩ hc.base hc'.base hc.frame hc'.frame
  refine ⟨?_, IfLoopInvL.mk' hc' hinv' ⟨?_, ?_⟩ (he.msg.congr_ne_st hblk) rfl
    (fun _ => he.ret0) he.headC (he.headOk.congr (fun b hb _ => hblk b (ctx.headBlk_ne_st hb))
      (hd_tot_ne_st he.headOk.2 hblk))
    (by dsimp only; decide) (fun h => absurd h (by dsimp only; decide))
    ⟨⟨fun _ => by dsimp only; decide, (HdOutFr.of_ne_st hc hblk).ou he.ou rfl,
      (HdOutFr.of_ne_st hc hblk).mc he.mc, he.headC⟩, he.ws, hd_tot_ne_st he.headOk.2 hblk⟩⟩
  · rw [hmeas, hmeas']
    exact ifMeasOf_lt_of_rank (by decide) (Nat.le_refl _) (by decide)
  · intro hm0 hb0 hhv
    obtain ⟨hb, hl, _⟩ := he.ghost.noInput hm0 hb0 hhv
    exact ⟨hb, hl, Or.inr rfl⟩
  · intro hlt
    have := he.ghost.outReset hlt
    rw [hmode0] at this
    exact absurd this (by decide)

/-! ## 6. The rest of the case (after `NEEDBITS(16)`), as an explicit obligation -/

/-- Obligation for the statements after `NEEDBITS(16)` (gzip arm, `head->done`, zlib checks). -/
def HeadRestVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (rv rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s2 : SymState) (k : ContPost)
    (n : Nat) (rest : List AnnStmt),
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) →
    HeadEntry ctx rv sf sv s → n = ifMeas ctx s → sf.wrap ≠ 0 →
    IfCore ctx rv2 sf sv s2 → 16 ≤ rv2.bits → rv2.bits ≤ max rv.bits 23 → NbAgree rv rv2 →
    s2.mem = s.mem → s2.os = s.os → IfCaseK ctx n k →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (ifHeadGzip :: ifHeadDone :: (ifHeadZlib ++ rest))

/-! ## 7. The `case HEAD:` theorem -/

/-- `case HEAD:`: from the loop invariant with `mode = HEAD`, the body (ending in `break`) reaches
the loop `break` with `IfLoopInvL` at a strictly smaller measure, or `goto inf_leave` with
`IfLeavePost`.  Open inputs: `hstep` (G11, shared lemma) and `hrestVC` (statements after
`NEEDBITS(16)`, see `InflateMainHeadRest`). -/
theorem vc_head_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hstep : IfInvStep ctx) (hrestVC : HeadRestVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) := by
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
    (ifHeadWrap0 :: ifNeedAnn ctx strict 16 :: (ifHeadGzip :: ifHeadDone :: (ifHeadZlib ++ rest)))
  refine if_seq1 (fun s' => s' = s ∧ sf.wrap ≠ 0) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_head_wrap0 he.core (fun hw s' hc' _ hblk => ?_) (fun hw => ⟨rfl, hw⟩)) ?_
  · obtain ⟨hlt, hinv⟩ := head_wrap0_brk hstep he hw hc' hblk
    exact hK.brk s' (hn ▸ hlt) hinv
  rintro s1 ⟨rfl, hw⟩
  refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 16 ≤ rv2.bits ∧
      rv2.bits ≤ max rv.bits 23 ∧ NbAgree rv rv2 ∧ s2.mem = s1.mem ∧ s2.os = s1.os)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · unfold ifNeedAnn
    refine vc_needbits (e := .lit ((16 : Nat) : Int)) (nValFn := fun _ => 16) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits ((16 : Nat) : Int)) he.core (by decide) rfl
      (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
    · intro rv' s' hc' h0 _ hag hmem _
      exact hK.leave s' (head_leave_of_pull he hc' h0 hag hmem)
    · intro rv' s' hc' hlo hhi hag hmem hos
      exact ⟨rv', hc', hlo, hhi, hag, hmem, hos⟩
  rintro s2 ⟨rv2, hc2, hlo2, hhi2, hag2, hmem2, hos2⟩
  exact hrestVC rv rv2 sf sv s1 s2 k n rest hrest he hn hw hc2 hlo2 hhi2 hag2 hmem2 hos2 hK

end Zlib.Proof.InflateMain

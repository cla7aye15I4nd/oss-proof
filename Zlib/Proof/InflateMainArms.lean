import Zlib.Proof.InflateMainLoop
import Zlib.Proof.InflateMainCopy
import Zlib.Proof.InflateMainTableStep
import Zlib.Proof.InflateMainTail
import Zlib.Proof.InflateMainMidVC

/-!
# `Zlib.Proof.InflateMainArms` — the proved switch arms as `IfArmOK`, and the main-loop theorem

`ifa_type`, `ifa_typedo`, `ifa_stored`, `ifa_copy_`, `ifa_copy`, `ifa_table` (given the LENLENS
continuation), `ifa_done`, `ifa_bad`, `ifa_mem`, `ifa_sync`, `ifa_default`; `if_main_loop`: the
`for (;;) switch` loop with every other case label as the hypothesis `hothers`;
`if_main_tail` / `if_main_tail_epi`: statements 22.. of `inflate()` (loop + `inf_leave:` epilogue).

Hand-off: the prologue (statements 0..21: local declarations, the `inflateStateCheck` /
`next_out` / `next_in` check returning `Z_STREAM_ERROR`, `state = strm->state`, TYPE → TYPEDO,
`LOAD()`, `in = have; out = left; ret = Z_OK;`) establishing `IfLoopInvM` and `IfCtx` from
`InflatePreG`, then the `FrozenCallSafeSpec` assembly (cf. `InfbackMain5`..`14`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW erase_annotateInfbackList vcStmtListGen_mode_sound)

set_option maxRecDepth 200000

/-- A `case v:` label with a `nop` body in front of a statement list is transparent. -/
theorem ifa_strip_case {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {v : Int} {hd : AnnStmt}
    {tl : List AnnStmt}
    (h : vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.caseStmt v .nop :: hd :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk] at h
  exact h

theorem ifa_eraseList_append (a b : List AnnStmt) :
    AnnStmt.eraseList (a ++ b) = AnnStmt.eraseList a ++ AnnStmt.eraseList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, AnnStmt.eraseList_cons, AnnStmt.eraseList_cons, ih]; rfl

variable {ctx : IfCtx} {strict : Bool}

theorem ifa_type (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfArmOK ctx strict (ifSwitchList.drop 68) 16191 :=
  fun _ _ _ _ _ _ hK _ hh hm hn =>
    ⟨_, erase_ifTypeAnn ctx strict, if_step_type_ctx hbud hK hh hn (Or.inl hm)⟩

theorem ifa_typedo (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfArmOK ctx strict (ifSwitchList.drop 70) 16192 :=
  fun _ _ _ _ _ _ hK _ hh hm hn =>
    ⟨_, erase_ifTypedoAnn ctx strict, if_step_typedo_ctx hbud hK hh hn (Or.inr hm)⟩

theorem ifa_stored (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfArmOK ctx strict (ifSwitchList.drop 78) 16193 :=
  fun _ _ _ _ _ _ hK _ hh hm hn =>
    ⟨_, erase_ifStoredAnn ctx strict, if_step_stored_ctx hbud hK hh hn hm⟩

theorem ifa_copy_ (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfArmOK ctx strict (ifSwitchList.drop 86) 16194 := by
  intro n kp rv sf sv s hK _ hh hm hn
  have h := if_copy_step ctx strict n kp hbud hK rv sf sv s hh hm (fun hs => Nat.le_of_eq (hn hs).symm)
  obtain ⟨a1, tl, hct⟩ : ∃ a1 tl, ifCopyAnn = .caseStmt 16194 .nop :: a1 :: tl := ⟨_, _, rfl⟩
  rw [hct] at h
  refine ⟨a1 :: tl, ?_, ifa_strip_case h⟩
  have he := erase_ifCopyAnn
  rw [hct] at he
  have : ifSwitchList.drop 86 = (ifSwitchList.drop 85).drop 1 := by rw [List.drop_drop]
  rw [this, ← he]; rfl

theorem ifa_copy (hbud : strict = true → ctx.osIn.readBudget.isSome = true) :
    IfArmOK ctx strict (ifSwitchList.drop 88) 16195 := by
  intro n kp rv sf sv s hK _ hh hm hn
  have h := if_copy_entry ctx strict n kp hbud hK rv sf sv s hh hm (fun hs => Nat.le_of_eq (hn hs).symm)
  obtain ⟨a1, tl, hct⟩ : ∃ a1 tl, ifCopyAnn.drop 2 = .caseStmt 16195 .nop :: a1 :: tl := ⟨_, _, rfl⟩
  rw [hct] at h
  refine ⟨a1 :: tl, ?_, ifa_strip_case h⟩
  have he : AnnStmt.eraseList (ifCopyAnn.drop 2) = ifSwitchList.drop 87 := rfl
  rw [hct] at he
  have : ifSwitchList.drop 88 = (ifSwitchList.drop 87).drop 1 := by rw [List.drop_drop]
  rw [this, ← he]; rfl

/-- TABLE, given the LENLENS / CODELENS continuation `tl` (third agent). -/
theorem ifa_table {tl : List AnnStmt} (htl : AnnStmt.eraseList tl = ifSwitchList.drop 103)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl) :
    IfArmOK ctx strict (ifSwitchList.drop 93) 16196 := by
  intro n kp rv sf sv s hK hR hh hm hn
  refine ⟨ifTableHeadAnn ctx strict ++ tl, ?_, if_step_table hK hh hn hm hno (hlen n kp hK hR)⟩
  rw [ifa_eraseList_append, erase_ifTableHeadAnn, htl]
  rfl

-- `IfLeavePostG` versions of `if_case_done` / `if_case_bad`.
/-- `case DONE: ret = Z_STREAM_END; goto inf_leave;` -/
theorem ifa_case_doneG {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = M_DONE)
    (hk : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 182) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 1) hh.core rfl rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_,
      hh.lf.step (Or.inr ⟨rfl, rfl, rfl⟩) rfl (hm ▸ hh.lf.2.2)⟩)
  · exact ⟨BitVec.ofInt 32 1, rfl, fun h => absurd h (by decide), Or.inr (Or.inl (by decide))⟩
  · intro r hr _ hm0 hb0
    have hr' : r = BitVec.ofInt 32 1 := by injection hr with _ h; exact h.symm
    have hle := hh.core.in_buf.1
    rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
    · exact hlt
    · obtain ⟨_, _, hmd⟩ := hh.ghost.noInput hm0 hb0 (by omega)
      rw [hmode] at hmd; rcases hmd with h | h <;> cases h

/-- `case BAD: ret = Z_DATA_ERROR; goto inf_leave;` -/
theorem ifa_case_badG {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s)
    (hk : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 185) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 (-3)) hh.core rfl rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast]
      rw [vcUnary_int_mk]
      dsimp only [vcUnBody]
      have hv3 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) = 3 := by decide
      rw [hv3]
      refine ⟨fun _ => by decide, ?_⟩
      change K (.int .i32 (BitVec.ofInt 32 (-3))) (.int .i32) _ _ _
      exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_,
      hh.lf.step (Or.inr ⟨rfl, rfl, rfl⟩) rfl (hm ▸ hh.lf.2.2)⟩)
  · exact ⟨BitVec.ofInt 32 (-3), rfl, fun h => absurd h (by decide), Or.inr (Or.inr (by decide))⟩
  · intro r hr h1
    have hr' : r = BitVec.ofInt 32 (-3) := by injection hr with _ h; exact h.symm
    subst hr'; exact absurd h1 (by decide)

theorem ifa_done : IfArmOK ctx strict (ifSwitchList.drop 182) 16208 :=
  fun _ _ _ _ _ _ hK _ hh hm _ =>
    ⟨_, erase_annotateInfbackList _ _ _ _, ifa_case_doneG hh hm hK.2⟩

theorem ifa_bad : IfArmOK ctx strict (ifSwitchList.drop 185) 16209 :=
  fun _ _ _ _ _ _ hK _ hh _ _ =>
    ⟨_, erase_annotateInfbackList _ _ _ _, ifa_case_badG hh hK.2⟩

theorem ifa_mem : IfArmOK ctx strict (ifSwitchList.drop 188) 16210 :=
  fun _ _ _ _ _ _ _ hR hh hm _ =>
    ⟨_, erase_annotateInfbackList _ _ _ _, if_case_memE hh hm hR.errE⟩

theorem ifa_sync : IfArmOK ctx strict (ifSwitchList.drop 190) 16211 :=
  fun _ _ _ _ _ _ _ hR hh hm _ =>
    ⟨_, erase_annotateInfbackList _ _ _ _, if_case_syncE hh hm hR.errE⟩

theorem ifa_default (v : Nat) (hv : ∀ w ∈ ifCaseVals, w ≠ (v : Int)) :
    IfArmOK ctx strict (ifSwitchList.drop 191) v := by
  intro _ _ _ _ _ _ _ hR hh hm _
  refine ⟨_, erase_annotateInfbackList _ _ _ _, if_case_defaultE hh ?_ hR.errE⟩
  rw [hm]
  by_cases hlo : v < 16180
  · exact Or.inr (Or.inr (Or.inl hlo))
  · by_cases hhi : 16211 < v
    · exact Or.inr (Or.inr (Or.inr hhi))
    · exfalso
      have : v = 16180 ∨ v = 16181 ∨ v = 16182 ∨ v = 16183 ∨ v = 16184 ∨ v = 16185 ∨ v = 16186 ∨
        v = 16187 ∨ v = 16188 ∨ v = 16189 ∨ v = 16190 ∨ v = 16191 ∨ v = 16192 ∨ v = 16193 ∨
        v = 16194 ∨ v = 16195 ∨ v = 16196 ∨ v = 16197 ∨ v = 16198 ∨ v = 16199 ∨ v = 16200 ∨
        v = 16201 ∨ v = 16202 ∨ v = 16203 ∨ v = 16204 ∨ v = 16205 ∨ v = 16206 ∨ v = 16207 ∨
        v = 16208 ∨ v = 16209 ∨ v = 16210 ∨ v = 16211 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> exact hv _ (by simp [ifCaseVals]) rfl

/-- Mode values whose arms are proved here. -/
def ifMineVals : List Nat :=
  [16191, 16192, 16193, 16194, 16195, 16196, 16208, 16209, 16210, 16211]

/-- **The main loop** of `inflate()`: from `IfLoopInvM` the `for (;;) switch` statement is
verified, given the LENLENS continuation of TABLE (`tl`, `htl`, `hno`, `hlen`) and one `IfArmOK`
per remaining case label (`hothers`: HEAD..DICT, LENLENS..LENGTH). -/
theorem if_main_loop {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IfLoopInvM ctx strict (ifMeas ctx s) s)
    (hg : ∀ s_g, IfLeavePostG ctx s_g → kp.onGoto "inf_leave" s_g)
    (hret : IfRetKG ctx kp)
    {tl : List AnnStmt} (htl : AnnStmt.eraseList tl = ifSwitchList.drop 103)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl)
    (hothers : ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals →
      IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v) :
    W Q (.running (.stmt ifForStmt) env blks m s.os k) := by
  refine if_for_switch hm hk hr hinit hg hret (fun v i hi => ?_) (fun v hv => ifa_default v hv)
  by_cases hmine : v ∈ ifMineVals
  · simp only [ifMineVals, List.mem_cons, List.not_mem_nil, or_false] at hmine
    rcases hmine with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [ifCaseTbl] at hi; subst hi)
    · exact ifa_type hbud
    · exact ifa_typedo hbud
    · exact ifa_stored hbud
    · exact ifa_copy_ hbud
    · exact ifa_copy hbud
    · exact ifa_table htl hno hlen
    · exact ifa_done
    · exact ifa_bad
    · exact ifa_mem
    · exact ifa_sync
  · exact hothers v i hi hmine

theorem inflateFnStmts_drop22 : inflateFnStmts.drop 22 = ifForStmt :: ifLeaveRaw := rfl

/-- Statements 22.. of `inflate()`: the main loop joined to `inf_leave: … return ret;`, from
`IfLoopInvM`, given the epilogue VC `hepi` (from `if_leave_of_tailG` / `if_leave_tail_ofG`), the
return obligation `hret`, the LENLENS continuation of TABLE and the remaining case arms. -/
theorem if_main_tail {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IfLoopInvM ctx strict (ifMeas ctx s) s)
    (hret : IfRetKG ctx kp)
    (hepi : ∀ s, IfLeavePostG ctx s →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
        (ifLeaveK kp.onReturn) s ifLeaveAnn)
    {tl : List AnnStmt} (htl : AnnStmt.eraseList tl = ifSwitchList.drop 103)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl)
    (hothers : ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals →
      IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (inflateFnStmts.drop 22) k)) := by
  rw [inflateFnStmts_drop22]
  refine hm.rules.of_det_state rfl ?_
  have hkRest : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer
      { kp with normal := fun _ => False, onGoto := fun lbl s' => lbl = "inf_leave" ∧ IfLeavePostG ctx s' }
      (.stmts ifLeaveRaw k) := by
    refine hk.stmts_prepend _ _ _ (fun _ _ _ _ _ _ h => h.elim) ?_
    rintro lbl cur1 s1 env1 blks1 m1 hr1 ⟨rfl, hgp⟩
    refine ⟨.nop, env1, blks1, m1, .stmts ifLeaveNoLblRaw k, rfl, ?_⟩
    rw [← erase_ifLeaveAnn]
    refine vcStmtListGen_mode_sound hm ctx.specs hk hr1 ?_
    refine vcStmtListGen_mono ?_ (hepi s1 hgp)
    exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h, fun _ _ h => h.elim⟩
  exact if_main_loop hbud hm hkRest hr hinit (fun _ h => ⟨rfl, h⟩) hret htl hno hlen hothers

/-- `if_main_tail` with the epilogue plugged in (`if_epilogue`, `if_ro0_of`). Open inputs:
`hgS` / `hgU` / `hgUf` (gaps G29b/G31/G32, `hacc`), `hdir` (window-allocating path, G33), `htl` / `hno` / `hlen` (LENLENS…), `hothers` (other arms). -/
theorem if_main_tail_epi {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IfLoopInvM ctx strict (ifMeas ctx s) s)
    (hret : IfRetKG ctx kp)
    (hgS : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s →
      IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b))
    (hgU : ∀ s rv sf sv m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win?.isSome = true →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hgUf : ∀ s rv sf sv (r : BitVec 32) m' os', IfCore ctx rv (restoreFields rv sf) sv s →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 r) m' os' →
      r ≠ 0 →
      readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head")
    (hdir : ∀ s rv sf sv m' os' mF, (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD → ctx.bits0 = 0 →
        rv.have_ < ctx.availIn0) →
      IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
      InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
      IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      IfWinCond ctx rv (restoreFields rv sf) →
      FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
      ctx.iw.win? = none →
      (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
        MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
        MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
      (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
      ∀ J : SymState → Prop,
        (∀ m'', IfPostQ ctx rv m'' os' ∨ IfPostDirect ctx kp rv m'' os' → J (ifTailSt ctx rv m'' os')) →
        vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32)
          { ifLeaveK kp.onReturn with normal := J } (ifTailSt ctx rv mF os') ((ifLeaveAnn.drop 7).take 2))
    {tl : List AnnStmt} (htl : AnnStmt.eraseList tl = ifSwitchList.drop 103)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfLenlensStep ctx strict (ctx.contracts strict) n kp tl)
    (hothers : ∀ v i, (v, i) ∈ ifCaseTbl → v ∉ ifMineVals →
      IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (inflateFnStmts.drop 22) k)) :=
  if_main_tail hbud hm hk hr hinit hret (if_epilogue hbud (if_ro0_of (fun _ _ _ _ hc b hb => hc.frame.head_meta b hb)) (ifp_hmem hret (ifq_hmgap hgS hgUf)) (ifp_hrest hret (ifq_hmidQ (ifm_hvc (ifm_crcC ctx strict) (ifm_adlC ctx strict) hbud) hgS hgU hdir))) htl hno hlen hothers

end Zlib.Proof.InflateMain

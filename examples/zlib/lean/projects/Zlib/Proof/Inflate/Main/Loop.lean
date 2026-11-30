import Zlib.Proof.Inflate.Main.Dispatch
import Zlib.Proof.Inflate.Main.Return
import Zlib.Proof.Inflate.Main.Specs
import Zlib.Proof.Infback.Modes.Stored

/-!
# `Zlib.Proof.InflateMainLoop` — the `for (;;) switch (state->mode)` rule of `inflate()`

* `IfLoopInvM`: the loop invariant (`IfHead` + the measure in strict mode).
* `IfArmOK ctx strict L v`: the plug-in shape of a case theorem (an annotated list erasing to
  the switch target `L`, verified as a loop step against `IfStepK` / `IfRetKG` from every
  `IfHead` state in mode `v`).
* `ifl_case_block` (port of `ib_case_block`), `ifl_read_mode`, `if_for_switch`: the loop rule
  from one `IfArmOK` per case label (`ifCaseTbl`) plus `default:` — proved.
* `IfStepK` (in `InflateMainTypeStep`): `break` with `IfHead` at a smaller measure (strict mode);
  `goto inf_leave` with `IfLeavePostG` (Term; `IfLeavePost` + `IfLeaveFacts`, from the case's
  `IfHead` via `IfLeaveFacts.step`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW wpMode_forSwitch wpMode_block_cons vcStmtListGen_mode_sound
  exitBlock_same_len infStatePtrTy)

set_option maxRecDepth 200000

/-- Loop invariant: the shared `IfHead` facts, and `n` is the measure in strict mode. -/
def IfLoopInvM (ctx : IfCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, IfHead ctx rv sf sv s ∧ (strict = true → n = ifMeas ctx s)

/-- **Plug-in shape of a case theorem.** For switch target `L` (the statements after the case
label) and mode value `v`: from any `IfHead` state in mode `v`, with the loop continuation `kp`
obeying `IfStepK` (break at a smaller measure, `goto inf_leave` with `IfLeavePost`) and `IfRetKG`
(any `return` with `IfCallPostG`), some annotation of `L` is verified. -/
def IfArmOK (ctx : IfCtx) (strict : Bool) (L : List CStmt) (v : Nat) : Prop :=
  ∀ (n : Nat) (kp : ContPost) rv sf sv s, IfStepK ctx strict n kp → IfRetKG ctx kp →
    IfHead ctx rv sf sv s → sf.mode.toNat = v → (strict = true → n = ifMeas ctx s) →
    ∃ ann : List AnnStmt, AnnStmt.eraseList ann = L ∧
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s ann

/-- An `IfArmOK` from a case theorem over one fixed annotated list (the usual shape: `ann`
erases to the target by `rfl` / `erase_annotateInfbackList`). -/
theorem IfArmOK.of_list {ctx : IfCtx} {strict : Bool} {L : List CStmt} {v : Nat} (ann : List AnnStmt)
    (he : AnnStmt.eraseList ann = L)
    (h : ∀ (n : Nat) (kp : ContPost) rv sf sv s, IfStepK ctx strict n kp → IfRetKG ctx kp →
      IfHead ctx rv sf sv s → sf.mode.toNat = v → (strict = true → n = ifMeas ctx s) →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s ann) :
    IfArmOK ctx strict L v :=
  fun n kp rv sf sv s hK hR hh hm hn => ⟨ann, he, h n kp rv sf sv s hK hR hh hm hn⟩

/-- Case labels `(value, index in ifSwitchList)`. -/
def ifCaseTbl : List (Nat × Nat) :=
  [(16180, 0), (16181, 17), (16182, 26), (16183, 32), (16184, 38), (16185, 41), (16186, 45),
   (16187, 49), (16188, 52), (16189, 58), (16190, 63), (16191, 67), (16192, 69), (16193, 77),
   (16194, 85), (16195, 87), (16196, 92), (16197, 103), (16198, 113), (16199, 128), (16200, 130),
   (16201, 143), (16202, 147), (16203, 156), (16204, 159), (16205, 169), (16206, 175),
   (16207, 178), (16208, 181), (16209, 184), (16210, 187), (16211, 189)]

theorem if_switch_tbl {v i : Nat} (h : (v, i) ∈ ifCaseTbl) :
    Sem.findSwitchTarget (v : Int) (.block ifSwitchList) =
      some (.block (.nop :: ifSwitchList.drop (i + 1))) := by
  simp only [ifCaseTbl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem if_mode_cases (v : Nat) :
    (∃ i, (v, i) ∈ ifCaseTbl) ∨ (∀ w ∈ ifCaseVals, w ≠ (v : Int)) := by
  by_cases h : 16180 ≤ v ∧ v ≤ 16211
  · left
    obtain ⟨h1, h2⟩ := h
    have : v = 16180 ∨ v = 16181 ∨ v = 16182 ∨ v = 16183 ∨ v = 16184 ∨ v = 16185 ∨ v = 16186 ∨
      v = 16187 ∨ v = 16188 ∨ v = 16189 ∨ v = 16190 ∨ v = 16191 ∨ v = 16192 ∨ v = 16193 ∨
      v = 16194 ∨ v = 16195 ∨ v = 16196 ∨ v = 16197 ∨ v = 16198 ∨ v = 16199 ∨ v = 16200 ∨
      v = 16201 ∨ v = 16202 ∨ v = 16203 ∨ v = 16204 ∨ v = 16205 ∨ v = 16206 ∨ v = 16207 ∨
      v = 16208 ∨ v = 16209 ∨ v = 16210 ∨ v = 16211 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp [ifCaseTbl]
  · right
    intro w hw he
    simp only [ifCaseVals, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega

/-- Rvalue `state->mode`. -/
theorem ifl_read_mode {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hK : ∀ ty, K (.int .u32 sf.mode) ty s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (.arrow (.var "state") "mode") K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + (8 : Nat)))
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      hc.state_at (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _⟩ := id hc.base.st_meta
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK _⟩

theorem ifl_regs_len {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : s.regs.length = 15 ∧ s.stack.length = 3 := by
  rw [hc.regs_eq, hc.stack_eq]; exact ⟨rfl, rfl⟩

/-- Enter a switch arm `{ ; arm… }` and discharge the block-exit wrappers (port of
`ib_case_block`). -/
theorem ifl_case_block {ctx : IfCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {L : List CStmt} {t1 : CStmt} {ts : List CStmt}
    (hL : L = t1 :: ts)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IfCore ctx rv sf sv s)
    (hg : ∀ s_g, IfLeavePostG ctx s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ifMeas ctx s' < n) → IfLoopInvM ctx strict (ifMeas ctx s') s' →
      kp.onBreak s')
    (hret : IfRetKG ctx kp)
    (hcase : ∀ (kp' : ContPost) (k' : Cont),
      ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) (cur :: outer) kp' k' →
      Refines ctx.prog.tags ctx.baseEnv [] (cur :: outer) s env [] m →
      IfStepK ctx strict n kp' → IfRetKG ctx kp' →
      W Q (.running (.stmt .nop) env [] m s.os (.stmts L k'))) :
    W Q (.running (.stmt (.block (.nop :: L))) env blks m s.os k) := by
  subst hL
  obtain ⟨hrl, hsl⟩ := ifl_regs_len hc
  refine wpMode_block_cons hm .nop t1 ts hk hr (fun hin hr' => hcase _ _ hin hr' ⟨?_, ?_⟩ ?_)
  · intro s' rv' sf' sv' hh' hlt
    obtain ⟨hrl', hsl'⟩ := ifl_regs_len hh'.core
    show kp.onBreak (s'.exitBlock s.regs.length s.stack.length)
    rw [exitBlock_same_len (hrl'.trans hrl.symm) (hsl'.trans hsl.symm)]
    exact hbrk _ hlt ⟨rv', sf', sv', hh', fun _ => rfl⟩
  · intro s_g hgp
    obtain ⟨rv', sf', sv', hc', _⟩ := id hgp
    obtain ⟨hrl', hsl'⟩ := ifl_regs_len hc'
    show kp.onGoto "inf_leave" (s_g.exitBlock s.regs.length s.stack.length)
    rw [exitBlock_same_len (hrl'.trans hrl.symm) (hsl'.trans hsl.symm)]
    exact hg _ hgp
  · exact fun v m os h => hret v m os h

theorem ifSwitchList_drop_ne {i : Nat} (hi : i < 192) :
    ∃ t1 ts, ifSwitchList.drop i = t1 :: ts := by
  have hl : i < ifSwitchList.length := by rw [ifSwitchList_length]; exact hi
  exact ⟨_, _, List.drop_eq_getElem_cons hl⟩

theorem ifCaseTbl_lt {v i : Nat} (h : (v, i) ∈ ifCaseTbl) : i + 1 < 192 := by
  simp only [ifCaseTbl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  omega

/-- **The loop rule**: `for (;;) switch (state->mode) { … }` from `IfLoopInvM`, given one
`IfArmOK` per case label and one for `default:`. -/
theorem if_for_switch {ctx : IfCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IfLoopInvM ctx strict (ifMeas ctx s) s)
    (hg : ∀ s_g, IfLeavePostG ctx s_g → kp.onGoto "inf_leave" s_g)
    (hret : IfRetKG ctx kp)
    (harms : ∀ v i, (v, i) ∈ ifCaseTbl → IfArmOK ctx strict (ifSwitchList.drop (i + 1)) v)
    (hdef : ∀ v : Nat, (∀ w ∈ ifCaseVals, w ≠ (v : Int)) → IfArmOK ctx strict (ifSwitchList.drop 191) v) :
    W Q (.running (.stmt ifForStmt) env blks m s.os k) := by
  rw [ifForStmt_eq]
  refine wpMode_forSwitch hm _ _ (fun n s => IfLoopInvM ctx strict n s) (ifMeas ctx)
    (fun _ _ _ _ => rfl) hk hr ?_ ?_
  · cases strict
    · obtain ⟨rv, sf, sv, hh, _⟩ := hinit
      exact ⟨rv, sf, sv, hh, fun h => absurd h Bool.false_ne_true⟩
    · exact hinit
  intro W' hm' n kpS cur1 s1 env1 blks1 m1 hI _ hB hR hG hk1 hr1
  have hI' : IfLoopInvM ctx strict n s1 := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte] at hI
      obtain ⟨rfl, rv, sf, sv, hh, _⟩ := hI
      exact ⟨rv, sf, sv, hh, fun h => absurd h Bool.false_ne_true⟩
    · simpa using hI
  have hbrk' : ∀ s', (strict = true → ifMeas ctx s' < n) →
      IfLoopInvM ctx strict (ifMeas ctx s') s' → kpS.onBreak s' := by
    intro s' hlt hi
    rw [hB]
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rv, sf, sv, hh, _⟩ := hi
      exact ⟨rv, sf, sv, hh, fun h => absurd h Bool.false_ne_true⟩
    · simp only [↓reduceIte]; exact ⟨hlt rfl, hi⟩
  have hg' : ∀ s_g, IfLeavePostG ctx s_g → kpS.onGoto "inf_leave" s_g := by
    intro s_g h; rw [hG]; exact hg _ h
  have hret' : IfRetKG ctx kpS := by
    intro v m os h; rw [hR]; exact hret v m os h
  obtain ⟨rv, sf, sv, hh, hn⟩ := hI'
  refine ifl_read_mode hh.core (fun _ => ?_)
  have hv : Sem.valAsInt? (.int .u32 sf.mode) = some (.u32, (sf.mode.toNat : Int)) := rfl
  have harm : ∀ (L : List CStmt) (t1 : CStmt) (ts : List CStmt), L = t1 :: ts →
      IfArmOK ctx strict L sf.mode.toNat →
      ∀ cur2 env2 blks2 m2, Refines ctx.prog.tags ctx.baseEnv cur2 outer s1 env2 blks2 m2 →
      W' Q (.running (.stmt (.block (.nop :: L))) env2 blks2 m2 s1.os
        (.switchCont (.loop none none (.switchStmt (.arrow (.var "state") "mode") (.block ifSwitchList))
          false k))) := by
    intro L t1 ts hL hok cur2 env2 blks2 m2 hr2
    refine ifl_case_block hm' hL hk1 hr2 hh.core hg' hbrk' hret' (fun kp' k' hk' hr' hstep hret'' => ?_)
    obtain ⟨ann, he, hvc⟩ := hok n kp' rv sf sv s1 hstep hret'' hh rfl hn
    rw [← he]
    exact vcStmtListGen_mode_sound hm' ctx.specs hk' hr' hvc
  rcases if_mode_cases sf.mode.toNat with ⟨i, hi⟩ | hnd
  · obtain ⟨t1, ts, hL⟩ := ifSwitchList_drop_ne (ifCaseTbl_lt hi)
    exact ⟨_, _, _, hv, if_switch_tbl hi, harm _ t1 ts hL (harms _ _ hi)⟩
  · obtain ⟨t1, ts, hL⟩ := ifSwitchList_drop_ne (i := 191) (by decide)
    exact ⟨_, _, _, hv, if_switch_default _ hnd, harm _ t1 ts hL (hdef _ hnd)⟩

end Zlib.Proof.InflateMain

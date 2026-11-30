import Zlib.Proof.Infback.Main.Main2

/-!
# `Zlib.Proof.InfbackMain3` — switch dispatch over every mode value and the `for (;;)` loop
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ibLoopInv_zero {ctx : IbCtx} {n : Nat} {s : SymState}
    (h : IbLoopInv ctx false n s) : IbLoopInv ctx false 0 s := by
  obtain ⟨rv, sf, sv, hc, _, ha, hl⟩ := h
  exact ⟨rv, sf, sv, hc, fun h => absurd h Bool.false_ne_true, ha, hl⟩

/-- One switch dispatch from `IbLoopInv`: every mode value selects its arm (or `default`). -/
theorem vc_switch_arm {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {tgt : CStmt}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s) (hc : IbCore ctx strict rv sf sv s)
    (htgt : Sem.findSwitchTarget (sf.mode : Int) (.block ibSwitchList) = some tgt)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt tgt) env blks m s.os k) := by
  have hmode := hc.readNat_mode
  have hcases : sf.mode = 16191 ∨ sf.mode = 16193 ∨ sf.mode = 16196 ∨ sf.mode = 16200 ∨
      sf.mode = 16208 ∨ sf.mode = 16209 ∨
      (16191 ≠ (sf.mode : Int) ∧ 16193 ≠ (sf.mode : Int) ∧ 16196 ≠ (sf.mode : Int) ∧
        16200 ≠ (sf.mode : Int) ∧ 16208 ≠ (sf.mode : Int) ∧ 16209 ≠ (sf.mode : Int)) := by omega
  rcases hcases with h | h | h | h | h | h | h
  · rw [h] at htgt hmode; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_type)
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' hb' => vc_type_case_W hm hk' hr' hinv hmode hg' hb')
  · rw [h] at htgt hmode; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_stored)
    refine ib_case_block hm rfl hk hr hc hg hbrk (fun _ _ hk' hr' hg' hb' => ?_)
    rw [ibSwitchList_drop9 ctx strict (fun _ _ _ => True) (fun _ => 0)]
    exact vc_stored_case_inv hm (fun _ _ _ _ => rfl) hk' hr' hinv hmode hg' hb'
  · rw [h] at htgt hmode; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_table)
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' hb' => vc_table_len_case_final htail hm hk' hr' hinv hmode hg' hb')
  · rw [h] at htgt hmode; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_len)
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' hb' => vc_len_case_inv htail hm hk' hr' hinv hmode hg' hb')
  · rw [h] at htgt; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_done)
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' _ => vc_done_case_W hm hk' hr' hc hg')
  · rw [h] at htgt; obtain rfl := Option.some.inj (htgt.symm.trans ib_switch_bad)
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' _ => vc_bad_case_W hm hk' hr' hc hg')
  · rw [ib_switch_default _ h] at htgt; cases htgt
    exact ib_case_block hm rfl hk hr hc hg hbrk
      (fun _ _ hk' hr' hg' _ => vc_default_case_W hm hk' hr' hc hg')

/-- The main `for (;;) switch (state->mode) { ... }` loop from `IbLoopInv`. -/
theorem vc_for_switch {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinit : IbLoopInv ctx strict (ibMeas ctx s) s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) :
    W Q (.running (.stmt ibForStmt) env blks m s.os k) := by
  rw [show ibForStmt = .forStmt none none none
      (.switchStmt (.arrow (.var "state") "mode") (.block ibSwitchList)) from rfl]
  refine wpMode_forSwitch hm _ _ (fun n s => IbLoopInv ctx strict n s) (ibMeas ctx)
    (fun _ _ _ _ => rfl) hk hr ?_ ?_
  · cases strict
    · exact ibLoopInv_zero hinit
    · exact hinit
  intro W' hm' n kpS cur1 s1 env1 blks1 m1 hI _ hB _ hG hk1 hr1
  have hI' : IbLoopInv ctx strict n s1 := by
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte] at hI; obtain ⟨rfl, h⟩ := hI; exact h
    · simpa using hI
  have hbrk' : ∀ s', (strict = true → ibMeas ctx s' < n) →
      IbLoopInv ctx strict (ibMeas ctx s') s' → kpS.onBreak s' := by
    intro s' hlt hi
    rw [hB]
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ibLoopInv_zero hi
    · simp only [↓reduceIte]; exact ⟨hlt rfl, hi⟩
  have hg' : ∀ s_g, GotoLeavePost ctx strict s_g → kpS.onGoto "inf_leave" s_g := by
    intro s_g h; rw [hG]; exact hg _ h
  obtain ⟨rv, sf, sv, hc, _⟩ := id hI'
  refine vc_read_mode hc (fun _ => ?_)
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 sf.mode)) = some (.u32, (sf.mode : Int)) := by
    show some (IntKind.u32, ((BitVec.ofNat 32 sf.mode).toNat : Int)) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.state_at.1]
  obtain ⟨tgt, htgt⟩ : ∃ tgt, Sem.findSwitchTarget (sf.mode : Int) (.block ibSwitchList) = some tgt := by
    unfold Sem.findSwitchTarget
    cases Sem.findSwitchStmt (sf.mode : Int) false (.block ibSwitchList) with
    | some t => exact ⟨t, rfl⟩
    | none => exact ⟨_, rfl⟩
  exact ⟨_, _, tgt, hv, htgt, fun cur2 env2 blks2 m2 hr2 =>
    vc_switch_arm htail hm' hk1 hr2 hI' hc htgt hg' hbrk'⟩

end Zlib.Proof.Infback

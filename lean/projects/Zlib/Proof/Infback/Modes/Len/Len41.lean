import Zlib.Proof.Infback.Modes.Len.Len40

/-!
# `Zlib.Proof.InfbackModesLen41` — `LenTailW` from the distance part `LenDistW` (`[59..]`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Entry to `[59]` (distance root decode), after the length extra bits. -/
def LenDistEntry (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.length ∧ sf.length < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧ rv.bits ≤ 7 ∧ sv.here = some cv ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n)

/-- OPEN: `[59..68]` (distance decode, distance extra bits, "too far back" check, window copy). -/
def LenDistW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 59 59 (LenDistEntry ctx strict) (fun _ _ => False)

theorem lenTailW_of {ctx : IbCtx} {strict : Bool} (hd : LenDistW ctx strict) :
    LenTailW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlt, hb7, hhere, hlen, hme, hop0, _, hop64, hsl⟩ := hpre
  rw [ibSwitchList_len57 ctx strict (fun _ => cv.op.toNat &&& 15)]
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenExtraA _
    (fun s' => ∃ m3, s' = { s with mem := m3 } ∧ MemMutRange s.mem m3 ctx.ibw.stBid 116 120 ∧
      IbCore ctx strict rv { sf with extra := cv.op.toNat &&& 15 } sv { s with mem := m3 })
    (fun _ _ _ _ => rfl) hk hr
    (vc_len_extra hc hhere (fun m3 hmut hc3 => ⟨m3, rfl, hmut, hc3⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨m3, rfl, hmut, hc3⟩
  have hlt3 : IbLenTables ctx m3 { sf with extra := cv.op.toNat &&& 15 } :=
    IbLenTables.of_st_memMut_below_codes (by decide) hc.frame hc3.frame hc.ibw_inv hc3.ibw_inv hmut hlt
  have hlen' : sf.length < 2 ^ 16 := hlen ▸ cv.val.isLt
  refine wpMode_cons_stmt hm ctx.inSpecs (ibLenExtraIfA ctx strict (fun _ => cv.op.toNat &&& 15)) _
    (fun s' => LenExtPost ctx strict rv { sf with extra := cv.op.toNat &&& 15 } sv { s with mem := m3 } s')
    (fun _ _ _ _ => rfl) hk hr1
    (vc_len_extra_if hc3 hb7 Nat.and_le_right hlt3 hlen' (fun _ => rfl) hg (fun s' h => h)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨rv', sf', sv', hc', hb', hh', hmo', _, _, _, _, _, _, hlenle, _, _, hlt', hpm'⟩
  have hv1 : 1 ≤ cv.val.toNat := hsl.1 (hsl.2 hop0 hop64)
  refine hd hm hk hr2 ⟨rv', sf', sv', cv, hc', hmo'.trans hmo,
    ⟨Nat.le_trans (by show 1 ≤ sf.length; omega) hlenle.1, hlenle.2⟩, hlt', hb', hh'.trans hhere, fun hs => ?_⟩
    hg hbrk (fun _ _ _ _ _ _ h => h.elim)
  have h1 := hpm' hs
  have h2 := hme hs
  dsimp only at h1 h2
  omega

/-- `vc_table_len_case_final` with `LenDistW` as the only `LEN` hypothesis. -/
theorem vc_table_len_case_dist {ctx : IbCtx} {strict : Bool} (hdist : LenDistW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) :=
  vc_table_len_case_final (lenTailW_of hdist) hm hk hr hinv hmode hg hbrk

end Zlib.Proof.Infback

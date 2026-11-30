import Zlib.Proof.Infback.Modes.Len.Len11

/-!
# `Zlib.Proof.InfbackModesLen12` — `LEN` assembly with the remaining obligations

## Hand-off notes (TABLE + LEN, current)

* `TABLE` is closed: `vc_table_case_closed` (Table30) has no hypothesis; it hands `case LEN:` an
  `IbCore` state with mode `LEN`, `IbLenTables`, `bits ≤ 7` (restored from `≤ 22` via the
  `TableBitsPrefix` argument `PrefOK.pull` / `PrefOK.brk`, Table20) and measure `+ 14 < n`.
* `vc_table_len_case` (this file): `TABLE` + fall-through into `LEN`, and `vc_len_case`: the `LEN`
  body (`ibSwitchList.drop 49`). Remaining hypotheses (exactly three):
  - `LenFastBodyVC` (Len3): `RESTORE(); inflate_fast(strm, state->wsize); LOAD(); break;`
    (needs `InflateFastPre` from `IbCore`, incl. its `bits < 8`, and an `IbCore.step_fast`
    rebuild from `InfbackFastPost`; mode after the call is LEN / TYPE / BAD).
  - `LenSubW` (this file): `[51]` `if (here.op && (here.op & 0xf0) == 0) { last = here; for (;;)
    {...}; DROPBITS(last.bits); }` from `LenRootExit` to `LenLook`.
  - `LenTailW` (Len): `[57..]` length extra bits, distance decode, distance extra bits,
    "too far back" check and window copy loop.
* Proved this round: `RepTailVC` (Table30), fast-path guard (Len3), root lookup `[50]`
  (Len9–11, general `lencode` incl. `lenfix`), `[52]`/`[53]` (Len8), literal / end-of-block /
  invalid arms `[54..56]` (Len2, Len4–7).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem lenRootW_holds {ctx : IbCtx} {strict : Bool} :
    LenPartW ctx strict 50 51 (LenFall ctx strict) (LenRootExit ctx strict) := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  obtain ⟨rv, sf, sv, ⟨hc, hmo, hlt, hb7, hme⟩, _⟩ := hpre
  obtain ⟨tb, toff, hlc⟩ : ∃ tb toff, sf.lencode = .ptr tb toff := by
    obtain ⟨_, _, _, _, ⟨_, _, _, hll, _⟩, _⟩ := hlt
    rcases hll with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact ⟨_, _, hp⟩
    · exact ⟨_, _, hp⟩
  rw [ibSwitchList_len50 ctx strict n tb toff]
  exact wpMode_cons_stmt hm ctx.inSpecs (lenRootForA ctx strict n tb toff) _ (LenRootExit ctx strict n)
    (fun _ _ _ _ => rfl) hk hr (vc_len_root_for hc hmo hlt hlc hb7 hme hg (fun _ h => h))
    (fun cur1 s1 env1 blks1 m1 hr1 hex => hpost s1 cur1 env1 blks1 m1 hr1 hex)

/-- OPEN (part 2, second level): `[51]`. -/
def LenSubW (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 51 52 (LenRootExit ctx strict) (LenLook ctx strict)

theorem lenLookupW_of {ctx : IbCtx} {strict : Bool} (hsub : LenSubW ctx strict) :
    LenLookupW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  exact lenRootW_holds hm hk hr hpre hg hbrk (fun s1 cur1 env1 blks1 m1 hr1 hx =>
    hsub hm hk hr1 hx hg hbrk hpost)

/-- The `LEN` body from the three open obligations. -/
theorem vc_len_case {ctx : IbCtx} {strict : Bool}
    (hfast : LenFastBodyVC ctx strict) (hsub : LenSubW ctx strict) (htail : LenTailW ctx strict) :
    LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False) :=
  vc_len_W (lenFastW_of hfast) (lenDecodeW_of (lenLookupW_of hsub)) lenLitW_holds htail

/-- `TABLE` followed by `LEN` (fall-through), with only the `LEN` obligations open. -/
theorem vc_table_len_case {ctx : IbCtx} {strict : Bool}
    (hfast : LenFastBodyVC ctx strict) (hsub : LenSubW ctx strict) (htail : LenTailW ctx strict)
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
  vc_table_len (vc_len_case hfast hsub htail) hm hk hr hinv hmode hg hbrk

end Zlib.Proof.Infback

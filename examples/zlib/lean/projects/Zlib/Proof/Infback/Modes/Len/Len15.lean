import Zlib.Proof.Infback.Modes.Len.Len14

/-!
# `Zlib.Proof.InfbackModesLen15` — `LenSubW` from `LenSubBodyVC`; current `TABLE`+`LEN` theorem

## Hand-off notes (TABLE + LEN, current)

* `TABLE` is closed: `vc_table_case_closed` (Table30) has no hypothesis. It enters `case LEN:` with
  `IbCore`, mode `LEN`, `IbLenTables`, `bits ≤ 7` and measure `+ 14 < n`. (`bits ≤ 7` is restored
  from the decode loop's transient `≤ 22` by the `TableBitsPrefix` argument `PrefOK.pull` /
  `PrefOK.brk`, Table20; `InflateFastPre` needs `bits < 8`.)
* `vc_table_len_case'` (this file): `TABLE` + fall-through + the `LEN` body. Exactly three open
  hypotheses remain:
  - `LenFastBodyVC` (Len3): `RESTORE(); inflate_fast(strm, state->wsize); LOAD(); break;`
    (`InflateFastPre` from `IbCore`; an `IbCore.step_fast` rebuild from `InfbackFastPost`;
    after the call the mode is LEN / TYPE / BAD).
  - `LenSubBodyVC` (this file): body of `[51]` (`last = here; for (;;) {...}; DROPBITS(last.bits);`)
    from `LenRootExit`-style facts (root slot facts incl. `CodeSlotEntryValid`) to `LenLook`; the
    AST is `ibLenSubA` (Len13) with a free loop annotation (`Inv`, `meas` are existential).
  - `LenTailW` (Len): `[57..]` length extra bits, distance decode, distance extra bits, the
    "too far back" check and the window copy loop.
* Proved this round: `RepTailVC` (Table30), fast-path guard (Len3), root lookup `[50]`
  (Len9–11; general `lencode`, incl. `lenfix`), `[51]` guard and not-taken path (Len14),
  `[52]`/`[53]` (Len8), literal / end-of-block / invalid arms `[54..56]` (Len2, Len4–7).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibLenSubBodyA (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  .block [.expr (.assign .eq (.var "last") (.var "here")),
    .forLoop none none none (.block [ibSubHereAssign, ibSubBreak, ibPullByteAnn]) Inv meas,
    ibDropAnn (.member (.var "last") "bits")]

/-- OPEN (part 2, second level): the taken branch of `[51]`. -/
def LenSubBodyVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∃ (Inv : Nat → SymState → Nat → SymState → Prop) (meas : SymState → Nat),
  ∀ {n : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {cv : CodeVal},
    IbCore ctx strict rv sf sv s → sf.mode = MODE_LEN → IbLenTables ctx s.mem sf →
    sv.here = some cv → 1 ≤ cv.bits.toNat → cv.bits.toNat ≤ rv.bits → rv.bits < cv.bits.toNat + 8 →
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits < n) →
    (∃ used op bits val, PrefixCodeTable ctx.prog.tags s.mem sf.lencode sf.lenbits used false ∧
      cv = ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩ ∧
      op < 256 ∧ bits < 256 ∧ val < 65536 ∧
      CodeSlotEntryValid true false used sf.lenbits op bits val) →
    (∀ tb toff, sf.lencode = .ptr tb toff → cv.op.toNat &&& 16 = 0 → cv.op.toNat &&& 64 = 0 →
      cv.op.toNat ≠ 0 →
      SubtableBitsPrefix ctx.prog.tags s.mem tb (Int64.ofInt (toff.toInt + 4 * (cv.val.toNat : Int)))
        cv.op.toNat) →
    cv.op.toNat ≠ 0 → cv.op.toNat &&& 240 = 0 →
    (∀ s', LenLook ctx strict n s' → k.normal s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibLenSubBodyA (Inv n) meas)

theorem lenSubW_of {ctx : IbCtx} {strict : Bool} (hsb : LenSubBodyVC ctx strict) :
    LenSubW ctx strict := by
  obtain ⟨Inv, meas, hbody⟩ := hsb
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlt, hhere, hb1, _, hle, hb8, hme, hslot, hsubp⟩ := hpre
  rw [ibSwitchList_len51 (Inv n) meas]
  exact wpMode_cons_stmt hm ctx.inSpecs (ibLenSubA (Inv n) meas) _ (LenLook ctx strict n)
    (fun _ _ _ _ => rfl) hk hr
    (vc_len_sub_if (A := ibLenSubBodyA (Inv n) meas) hc hhere
      (fun h1 h2 => hbody hc hmo hlt hhere hb1 hle hb8 hme hslot hsubp h1 h2 (fun _ h => h) hg)
      (fun hnt => ⟨rv, sf, sv, cv, hc, hmo, hlt, hhere, hb1, hle, hb8, hme, by
        obtain ⟨_, op, bits, val, _, hcv, hop, _, hval, hent⟩ := hslot
        exact IbSlotOK.of_root hcv hop hval hent hnt⟩))
    (fun cur1 s1 env1 blks1 m1 hr1 hl => hpost s1 cur1 env1 blks1 m1 hr1 hl)

/-- The `LEN` body from the three open obligations. -/
theorem vc_len_case' {ctx : IbCtx} {strict : Bool}
    (hfast : LenFastBodyVC ctx strict) (hsub : LenSubBodyVC ctx strict) (htail : LenTailW ctx strict) :
    LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False) :=
  vc_len_case hfast (lenSubW_of hsub) htail

/-- `TABLE` followed by `LEN` (fall-through): open hypotheses `LenFastBodyVC`, `LenSubBodyVC`,
`LenTailW` only. -/
theorem vc_table_len_case' {ctx : IbCtx} {strict : Bool}
    (hfast : LenFastBodyVC ctx strict) (hsub : LenSubBodyVC ctx strict) (htail : LenTailW ctx strict)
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
  vc_table_len (vc_len_case' hfast hsub htail) hm hk hr hinv hmode hg hbrk

end Zlib.Proof.Infback

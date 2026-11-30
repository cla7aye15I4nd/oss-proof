import Zlib.Proof.Infback.Modes.Len.Len35

/-!
# `Zlib.Proof.InfbackModesLen36` — the `LEN` case with only `LenTailW` open

## Hand-off notes (TABLE + LEN, current)

* `TABLE` is closed (`vc_table_case_closed`, Table30).
* `LEN`: `vc_len_case_final` (body `ibSwitchList.drop 49` from `LenEntry`), `vc_len_case_inv`
  (switch target for mode `LEN` from `IbLoopInv`), `vc_table_len_case_final` (`TABLE` + fall-through).
  The ONLY open hypothesis is `LenTailW ctx strict` (Len): `[57..]` — length extra bits
  (`NEEDBITS(state->extra); state->length += BITS(state->extra); DROPBITS`), distance root decode
  (reuse `lenRootW_holds`'s proof with `distcode`/`distbits`; `vc_here_assign_gen` is generic in the
  table pointer but reads `state->lencode`, so a `distcode` copy is needed), second-level lookup
  (copy Len16–22 with `distcode`), the "invalid distance code" arm, `state->offset = here.val`,
  distance extra bits, the "too far back" check, and the window copy loop. Its input `LenDec3`
  carries `IbCore`, mode `LEN`, `IbLenTables`, `bits ≤ 7`, `here` with `length = here.val`, the
  measure, and `op ≠ 0`, `op & 32 = 0`, `op & 64 = 0`; it does not yet carry the slot validity
  (`CodeSlotEntryValid`, e.g. `op & 15 ≤ 5`, `length ≤ 258`), which `LenTailW` will need:
  thread it from `vc_here_assign_gen` / `vc_sub_here_assign` through `LenLook` / `LenDec` /
  `LenDec3` (they currently drop it).
* Proved this round: `LenSubBodyVC` (Len16–22: subtable index arithmetic `subIdx`, `PrefOKS`,
  `last = here`, subtable lookup loop with `bits ≤ 22`, prefix bound, `DROPBITS(last.bits)`) and
  `LenFastBodyVC` (Len23–35: `RESTORE`, `InflateFastPre` construction, the `inflate_fast` call,
  `InfbackFastPost` extraction, `LOAD`, rebuild of `IbCore` / `IbLenTables` / `IbLoopInv`, measure
  decrease). `InfbackFastPost` was sufficient as stated.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vc_len_case_final {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict) :
    LenPartW ctx strict 49 57 (fun n s => ∃ rv sf sv, LenEntry ctx strict n rv sf sv s)
      (fun _ _ => False) :=
  vc_len_case'' (lenFastBodyVC_of lenFastPostVC_holds) htail

/-- The `LEN` switch target (`nop :: ibSwitchList.drop 49`) from the loop invariant. -/
theorem vc_len_case_inv {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_LEN)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 49) k)) := by
  obtain ⟨rv, sf, sv, hc, hn, hact, hlt⟩ := hinv
  have hmo : sf.mode = MODE_LEN := by rw [hc.readNat_mode] at hmode; exact Option.some.inj hmode
  have hb : rv.bits < 8 := hact (by rw [hmo]; decide)
  refine vc_len_case_final htail hm hk hr ⟨rv, sf, sv, hc, hmo, hlt hmo, by omega, fun hs => ?_⟩ hg hbrk
    (fun _ _ _ _ _ _ h => h.elim)
  rw [hn hs, hc.ibMeas_eq]
  have hLa : isActiveMode MODE_LEN := by decide
  rw [hmo]
  simp only [hLa, ↓reduceIte]
  omega

/-- `TABLE` followed by `LEN`, with only `LenTailW` open. -/
theorem vc_table_len_case_final {ctx : IbCtx} {strict : Bool} (htail : LenTailW ctx strict)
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
  vc_table_len (vc_len_case_final htail) hm hk hr hinv hmode hg hbrk

end Zlib.Proof.Infback

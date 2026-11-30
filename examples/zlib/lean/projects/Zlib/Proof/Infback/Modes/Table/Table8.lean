import Zlib.Proof.Infback.Modes.Table.Table7

/-!
# `Zlib.Proof.InfbackModesTable8` — the assembled `TABLE` case (with named open obligations)

See the hand-off notes at the top of the newest `InfbackModesTable*.lean` file.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- OPEN (piece 3): `state->have = 0; while (state->have < state->nlen + state->ndist) {...}
if (state->mode == BAD) break;` (raw `ibSwitchList[34..36]`). -/
def TableDecodeW (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W →
  ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt},
    (∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none) →
    ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    IbCore ctx strict rv sf sv s → sf.mode = MODE_TABLE →
    257 ≤ sf.nlen → sf.nlen ≤ 286 → 1 ≤ sf.ndist → sf.ndist ≤ 30 → rv.bits ≤ 7 →
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M) → (strict = true → M + 14 < n) →
    sf.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
    1 ≤ sf.lenbits → sf.lenbits ≤ 15 →
    (∃ used, PrefixCodeTable ctx.prog.tags s.mem sf.lencode sf.lenbits used false) →
    (∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') →
    (∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_TABLE →
      257 ≤ sf'.nlen → sf'.nlen ≤ 286 → 1 ≤ sf'.ndist → sf'.ndist ≤ 30 → rv'.bits ≤ 7 →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) →
      LensOk ctx s'.mem (fun i => i < sf'.nlen + sf'.ndist) 15 →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts ((ibSwitchList.drop 34).take 3 ++ rest) k))

/-- OPEN (piece 4): end-of-block check, `inflate_table(LENS / DISTS, ...)` with their error arms,
`state->mode = LEN` (raw `ibSwitchList[37..47]`). -/
def TableTailW (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W →
  ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt},
    (∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none) →
    ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    IbCore ctx strict rv sf sv s → sf.mode = MODE_TABLE →
    257 ≤ sf.nlen → sf.nlen ≤ 286 → 1 ≤ sf.ndist → sf.ndist ≤ 30 → rv.bits ≤ 7 →
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M) → (strict = true → M + 14 < n) →
    LensOk ctx s.mem (fun i => i < sf.nlen + sf.ndist) 15 →
    (∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s') →
    (∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts ((ibSwitchList.drop 37).take 11 ++ rest) k))

theorem ibSwitchList_table_split (ctx : IbCtx) (strict : Bool) :
    ibSwitchList.drop 18 =
      AnnStmt.eraseList (ibTableHead ctx strict) ++
        (AnnStmt.eraseList (ibTableCLList ctx strict) ++
          (ibTableCodesCall :: (ibTableRetCheck "invalid code lengths set").erase ::
            ((ibSwitchList.drop 34).take 3 ++ ((ibSwitchList.drop 37).take 11 ++ ibSwitchList.drop 48)))) :=
  rfl

theorem ibSwitchList_drop48_nolbl :
    ∀ lbl e b rk, Sem.findInStmts lbl e b rk (ibSwitchList.drop 48) = none := fun _ _ _ _ => rfl

/-- The `TABLE` case (switch target `nop :: ibSwitchList.drop 18`, i.e. after `case TABLE:`) from
`IbLoopInv` with mode `TABLE`, up to the fall-through into `case LEN:`. `BAD` arms reach
`kp.onBreak` with `IbLoopInv` at a smaller `ibMeas`; `goto inf_leave` carries `GotoLeavePost`. -/
theorem vc_table_case_W {ctx : IbCtx} {strict : Bool}
    (hfp : InflateTableFootprint ctx) (hdec : TableDecodeW ctx strict) (htail : TableTailW ctx strict)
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
      kp.onBreak s')
    (hlen : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts (ibSwitchList.drop 48) k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) := by
  rw [ibSwitchList_table_split ctx strict]
  have hr48 := ibSwitchList_drop48_nolbl
  have hr37 : ∀ lbl e b rk, Sem.findInStmts lbl e b rk
      ((ibSwitchList.drop 37).take 11 ++ ibSwitchList.drop 48) = none := fun _ _ _ _ => rfl
  have hr34 : ∀ lbl e b rk, Sem.findInStmts lbl e b rk
      ((ibSwitchList.drop 34).take 3 ++ ((ibSwitchList.drop 37).take 11 ++ ibSwitchList.drop 48)) = none :=
    fun _ _ _ _ => rfl
  refine vc_table_prefix_W (tableCodesCallW_of hfp) hm hr34 hk hr hinv hmode hg hbrk
    (fun rv1 sf1 sv1 s1 cur1 env1 blks1 m1 hr1 hc1 hmo1 g1 g2 g3 g4 hb1 hme1 hlc1 hl1 hl2 hpre1 => ?_)
  refine hdec hm hr37 hk hr1 hc1 hmo1 g1 g2 g3 g4 hb1 (fun _ => Nat.le_refl _) hme1 hlc1 hl1 hl2 hpre1
    hg hbrk (fun rv2 sf2 sv2 s2 cur2 env2 blks2 m2 hr2 hc2 hmo2 q1 q2 q3 q4 hb2 hme2 hlens2 => ?_)
  exact htail hm hr48 hk hr2 hc2 hmo2 q1 q2 q3 q4 hb2 hme2 hme1 hlens2 hg hbrk
    (fun rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hc3 hmo3 hlt3 hb3 hme3 =>
      hlen rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hc3 hmo3 hlt3 hb3
        (fun hs => Nat.lt_of_le_of_lt (Nat.add_le_add_right (hme3 hs) 14) (hme1 hs)))

end Zlib.Proof.Infback

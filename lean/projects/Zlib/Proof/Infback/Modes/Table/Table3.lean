import Zlib.Proof.Infback.Modes.Table.Table2

/-!
# `Zlib.Proof.InfbackModesTable3` — `TABLE` prefix assembly, `DONE` / `BAD` / `default`

## Hand-off notes (TABLE slice)

Files (each compiles; import chain `InfbackModesStored → Table → Table2 → Table3`):
* `InfbackModesTable` (piece 1, DONE): `vc_table_head_W` — `NEEDBITS(14)`, `nlen`/`ndist`/`ncode`
  writes (`vc_table_field`, generic `vc_set_state_u32`, `ib_write_state_u32`, `IbStateAt.set_*`),
  `DROPBITS`, the "too many length or distance symbols" `BAD` arm (`vc_table_check`). Bridge
  `ibSwitchList_table_head` (rfl). Continuation gets `257 ≤ nlen ≤ 286`, `1 ≤ ndist ≤ 30`,
  `4 ≤ ncode ≤ 19`, `bits ≤ 7`, measure `+ 14 < n`.
* `InfbackModesTable2` (piece 2 up to the call, DONE): `vc_table_cl_W` — `state->have = 0`, the
  code-length-code loop (`tbl_cl_loop_W`, body `vc_tbl_cl_body`), the zero-fill loop
  (`tbl_zero_loop_W`), `state->next = state->codes`, `state->lencode = (code const *)state->next`,
  `state->lenbits = 7`. Key lemma `vc_lens_order_assign` (`state->lens[order[state->have++]] = rhs`,
  static `order[]` via `ib_order_facts`). Lens invariant `LensOk ctx m (ordSet sf) 7`;
  `ordSet_all` gives all `i < 19` once `have = 19`. Bridge `ibSwitchList_table_cl` (rfl).
  Loop measure `ibShaveMeas` (= 19 - `state->have`). Invariant bundle `TblSt`.
* `InfbackModesTable3`: `vc_table_prefix_W` assembles pieces 1+2 and the `if (ret)` arm
  (`vc_table_ret_check`) from `IbLoopInv`/mode `TABLE`, GIVEN the OPEN obligation
  `TableCodesCallW ctx strict` for `ret = inflate_table(CODES, ...)` (bridge
  `ibSwitchList_table_codes_call`). `DONE`/`BAD`/`default` instantiated against the raw switch
  (`vc_done_case_W` / `vc_bad_case_W` / `vc_default_case_W`, targets `drop 70/73/76`).

Next steps:
1. Prove `TableCodesCallW`: args via `ib_read_state_arr` (`lens`, `work`), `addrOf (paren arrow)`
   (`next`, `lenbits`), enum `CODES` (= 0); `InflateTablePre` needs `Readable` of `lens[0..18]`
   (DONE: `ib_lens_readable`, from `LensOk` via `ordSet_all` + `LensOk.mono`), TypedCells
   for `next`/`lenbits`, `cap = 1732 ≥ 592`, `Writable work 576`, and the 12
   `DisjointByteRanges` (all in `stBid`, disjoint offsets 136/160/168/808/1384). Post: rebuild
   `IbCore` from `FrozenInflateTablePost`'s `LocalEffect` (ranges at 136, 160, 808.., 1384..,
   none touching other `IbStateAt` offsets) — an `IbCore.step_table` analogous to `step_fixed`.
2. Piece 3 (code-length decode loop) and piece 4 (end-of-block check, LENS/DISTS calls,
   `IbLenTables`, `mode = LEN`, fall-through) are not started.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. `DONE` / `BAD` / `default` against the raw switch body -/

theorem ib_neg_side (v : Nat) (hv : v < 2 ^ 31) :
    (vcIntUnOp .neg .i32 (BitVec.ofInt IntKind.i32.bits (v : Int))).1 := by
  intro _
  change IntKind.i32.inRange (-(BitVec.ofInt 32 (v : Int)).toInt) = true
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
    ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]
  omega

/-- `case DONE: ret = Z_STREAM_END; goto inf_leave; ...` (switch target `nop :: drop 70`). -/
theorem vc_done_case_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 70) k)) :=
  vc_ret_goto_W hm (fun _ _ _ _ => rfl) hk hr hc (fun _ hK => ib_lit_any_vc hK) hg

/-- `case BAD: ret = Z_DATA_ERROR; goto inf_leave; ...` (switch target `nop :: drop 73`). -/
theorem vc_bad_case_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 73) k)) :=
  vc_ret_goto_W hm (fun _ _ _ _ => rfl) hk hr hc (fun _ hK => ib_neg_lit_vc (ib_neg_side 3 (by decide)) hK) hg

/-- `default: ret = Z_STREAM_ERROR; goto inf_leave;` (switch target `nop :: drop 76`). -/
theorem vc_default_case_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 76) k)) :=
  vc_ret_goto_W hm (fun _ _ _ _ => rfl) hk hr hc (fun _ hK => ib_neg_lit_vc (ib_neg_side 2 (by decide)) hK) hg

theorem ibSwitchList_tail_cases :
    (ibSwitchList.drop 69).take 1 = [.caseStmt 16208 .nop] ∧
    (ibSwitchList.drop 72).take 1 = [.caseStmt 16209 .nop] ∧
    (ibSwitchList.drop 75).take 1 = [.defaultStmt .nop] ∧ ibSwitchList.length = 78 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. `if (ret) { strm->msg = "invalid code lengths set"; state->mode = BAD; break; }` -/

def ibTableRetCheck (msg : String) : AnnStmt :=
  .ifStmt (.var "ret") (.block [.expr (ibMsg msg), .expr (ibSetMode "BAD"), .breakStmt]) none

theorem ibSwitchList_table_codes_check :
    (ibSwitchList.drop 33).take 1 = [AnnStmt.erase (ibTableRetCheck "invalid code lengths set")] := rfl

theorem vc_table_ret_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {r : BitVec IntKind.i32.bits} {msg : String}
    (hmsg : msg.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IbCore ctx strict rv sf sv s) (hret : rv.ret = .int .i32 r)
    (hbad : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os →
      k.onBreak s')
    (hok : r = 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ibTableRetCheck msg) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibTableRetCheck
  have hlu : (mkIbRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_var_mk, hlu, vcVarCont_some, hret]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => ?_, fun h0 => hok (Classical.byContradiction fun hne => h0 hne)⟩
  rw [vcStmtGen_block_cons_mk]
  refine vcStmtList_bad_msg hmsg hc (fun s' hc' hos hr hs => ?_)
  try dsimp only
  rw [exitBlock_same_len (by rw [hr]) (by rw [hs])]
  exact hbad s' hc' hos

/-! ## 3. `inflate_table(CODES, ...)` obligation and the assembled `TABLE` prefix -/

def ibTableCodesCallE : CExpr :=
  .assign .eq (.var "ret") (.call (.var "inflate_table")
    [.var "CODES", .arrow (.var "state") "lens", .lit 19,
     .addrOf (.paren (.arrow (.var "state") "next")), .addrOf (.paren (.arrow (.var "state") "lenbits")),
     .arrow (.var "state") "work"])

def ibTableCodesCall : CStmt := .expr ibTableCodesCallE

theorem ibSwitchList_table_codes_call : (ibSwitchList.drop 32).take 1 = [ibTableCodesCall] := rfl

/-- OPEN obligation: `ret = inflate_table(CODES, state->lens, 19, &(state->next), &(state->lenbits),
state->work);` under `ctx.inSpecs` (`ctx.inflateTable`, `InflateTablePre` / `InfbackTablePost`). -/
def TableCodesCallW (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {W : (Val → Mem → OSState → Prop) → RunState → Prop},
    ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W →
  ∀ {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt},
    (∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none) →
    ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k →
    Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m →
    TblSt ctx strict M 7 ordSet rv sf sv s → sf.shave = 19 →
    sf.snext = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
    sf.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
    sf.lenbits = 7 →
    (∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g) →
    (∀ (r : BitVec IntKind.i32.bits) rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → rv'.ret = .int .i32 r →
      sf'.mode = MODE_TABLE → sf'.nlen = sf.nlen → sf'.ndist = sf.ndist → rv'.bits = rv.bits →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ M) →
      sf'.lencode = sf.lencode →
      (r = 0 → 1 ≤ sf'.lenbits ∧ sf'.lenbits ≤ 15 ∧
        ∃ used, PrefixCodeTable ctx.prog.tags s'.mem sf'.lencode sf'.lenbits used false) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) →
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibTableCodesCall :: rest) k))

/-- `TABLE` from `IbLoopInv` (mode `TABLE`) through `if (ret) { ... break; }` after
`inflate_table(CODES, ...)`, given the call obligation `hcall`. On the way the `BAD` arms reach
`kp.onBreak` with `IbLoopInv` at a smaller `ibMeas`; `goto inf_leave` carries `GotoLeavePost`. -/
theorem vc_table_prefix_W {ctx : IbCtx} {strict : Bool} (hcall : TableCodesCallW ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_TABLE →
      257 ≤ sf'.nlen → sf'.nlen ≤ 286 → 1 ≤ sf'.ndist → sf'.ndist ≤ 30 → rv'.bits ≤ 7 →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      sf'.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
      1 ≤ sf'.lenbits → sf'.lenbits ≤ 15 →
      (∃ used, PrefixCodeTable ctx.prog.tags s'.mem sf'.lencode sf'.lenbits used false) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (AnnStmt.eraseList (ibTableHead ctx strict) ++
        (AnnStmt.eraseList (ibTableCLList ctx strict) ++
          (ibTableCodesCall :: (ibTableRetCheck "invalid code lengths set").erase :: rest))) k)) := by
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  have hrest3 : ∀ lbl e b rk, Sem.findInStmts lbl e b rk
      ((ibTableRetCheck "invalid code lengths set").erase :: rest) = none :=
    ib_nolbl_append hrest [ibTableRetCheck "invalid code lengths set"] (fun _ => rfl)
  have hrest2 : ∀ lbl e b rk, Sem.findInStmts lbl e b rk
      (ibTableCodesCall :: (ibTableRetCheck "invalid code lengths set").erase :: rest) = none :=
    ib_nolbl_append hrest [AnnStmt.expr ibTableCodesCallE, ibTableRetCheck "invalid code lengths set"]
      (fun _ => rfl)
  refine vc_table_head_W hm (ib_nolbl_append hrest2 (ibTableCLList ctx strict) (fun _ => rfl))
    hk hr hinv hmode hg hbrk
    (fun rv1 sf1 sv1 s1 cur1 env1 blks1 m1 hr1 hc1 hmo1 g1 g2 g3 g4 g5 g6 hb1 hme1 => ?_)
  refine vc_table_cl_W (M := infbackProgMeas s1.os rv1.have_ rv1.bits) hm hrest2 hk hr1 hc1 hmo1
    g1 g2 g3 g4 g5 g6 hb1 (fun _ => Nat.le_refl _) hg
    (fun rv2 sf2 sv2 s2 cur2 env2 blks2 m2 hr2 hst2 hsh2 hsn2 hlc2 hlb2 => ?_)
  refine hcall hm hrest3 hk hr2 hst2 hsh2 hsn2 hlc2 hlb2 hg
    (fun r rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hc3 hret3 hmo3 hnl3 hnd3 hb3 hme3 hlc3 hsucc => ?_)
  refine wpMode_cons_stmt hm ctx.inSpecs (ibTableRetCheck "invalid code lengths set") rest
    (fun s' => s' = s3 ∧ r = 0) hrest hk hr3
    (vc_table_ret_check (by decide) hc3 hret3 (fun s' hc' _ => hbrk s'
      (fun hs => by
        have := hme1 hs
        rw [hc'.ibMeas_eq]; simp only [hnaB, ↓reduceIte]; omega)
      ⟨_, _, _, hc', fun _ => rfl, fun hact => absurd hact hnaB, fun h => by cases h⟩)
      (fun h0 => ⟨rfl, h0⟩)) ?_
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨hs4, h0⟩
  subst hs4
  obtain ⟨_, _, q1, q2, q3, q4, _, _, qb, _, _⟩ := hst2
  obtain ⟨hlb1, hlb7, hpre⟩ := hsucc h0
  exact hnext rv3 sf3 sv3 _ cur4 env4 blks4 m4 hr4 hc3 hmo3 (by rw [hnl3]; exact q1)
    (by rw [hnl3]; exact q2) (by rw [hnd3]; exact q3) (by rw [hnd3]; exact q4) (by rw [hb3]; exact qb)
    (fun hs => Nat.lt_of_le_of_lt (Nat.add_le_add_right (hme3 hs) 14) (hme1 hs))
    (hlc3.trans hlc2) hlb1 hlb7 hpre

/-! ## 4. Towards `TableCodesCallW`: `lens[0..18]` is `Readable` -/

theorem ib_readVal_u16_inv {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {rv : Val}
    (hb : m.blocks b = some blk) (hrv : Sem.readVal tags m b off (.int .u16) = some rv) :
    ∃ bs, m.readBytes b off 2 = some bs ∧ ∃ v, Mem.decodeInt .u16 bs = some v ∧ rv = .int .u16 v := by
  unfold Sem.readVal at hrv
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb] at hrv
  cases hal : Mem.isAligned blk off IntKind.u16.align with
  | false => simp [hal, guard] at hrv
  | true =>
    simp only [hal, guard_true] at hrv
    have hbytes2 : IntKind.u16.bytes = 2 := rfl
    rw [hbytes2] at hrv
    cases hrb : m.readBytes b off 2 with
    | none => simp [hrb] at hrv
    | some bs =>
      simp only [hrb] at hrv
      cases hdec : Mem.decodeInt .u16 bs with
      | none => simp [hdec] at hrv
      | some bv => simp only [hdec, Option.some.injEq] at hrv; exact ⟨bs, rfl, bv, hdec, hrv.symm⟩

theorem ib_decodeInt_u16_bytes {x0 x1 : MemByte} {v : BitVec IntKind.u16.bits}
    (h : Mem.decodeInt .u16 [x0, x1] = some v) : (∃ u, x0 = .byte u) ∧ (∃ u, x1 = .byte u) := by
  cases x0 <;> cases x1 <;>
    simp_all [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits]

/-- `lens[0..18]` is a `Readable` 38-byte slice once every entry reads as a `u16`. -/
theorem ib_lens_readable {ctx : IbCtx} {m : Mem} {stblk : Block}
    (hb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size)
    (hl : LensOk ctx m (fun i => i < 19) 7) :
    Readable m (.ptr ctx.ibw.stBid (Int64.ofNat 168)) (2 * 19) := by
  have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have h168 : (Int64.ofNat 168).toInt.toNat = 168 := rfl
  refine ⟨ctx.ibw.stBid, Int64.ofNat 168, stblk, rfl, hb,
    inBounds_iff.mpr ⟨by decide, by rw [h168]; omega⟩, fun j hj => ?_⟩
  let i := j / 2
  have hi : i < 19 := by omega
  obtain ⟨_, v, hrv, _⟩ := hl i hi
  have hoff : (Int64.ofNat (168 + 2 * i)).toInt = ((168 + 2 * i : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  have hnat : (Int64.ofNat (168 + 2 * i)).toInt.toNat = 168 + 2 * i := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds stblk (Int64.ofNat (168 + 2 * i)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) 2 =
    some [stblk.bytes (168 + 2 * i + 0), stblk.bytes (168 + 2 * i + 1)] at hrb
  rw [Nat.add_zero] at hrb
  obtain ⟨bs, hrb', v', hdec, _⟩ := ib_readVal_u16_inv hb hrv
  rw [hrb] at hrb'; cases hrb'
  obtain ⟨⟨u0, h0⟩, ⟨u1, h1⟩⟩ := ib_decodeInt_u16_bytes hdec
  rw [h168]
  rcases (by omega : j = 2 * i ∨ j = 2 * i + 1) with hj' | hj'
  · refine ⟨u0, ?_⟩; rw [hj', ← h0]
  · refine ⟨u1, ?_⟩; rw [hj', ← h1, Nat.add_assoc]

end Zlib.Proof.Infback

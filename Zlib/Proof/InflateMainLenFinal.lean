import Zlib.Proof.InflateMainLenAll2
import Zlib.Proof.InflateMainLenFastD
import Zlib.Proof.InflateMainLenFastE

/-!
# `Zlib.Proof.InflateMainLenFinal` — the five arms, final hypothesis lists

`LnFinalHyps ctx strict`:
* `bud` — the contracts' budget side condition (`strict = true → readBudget.isSome`);
* callee gaps `TlG40` (CODES root / used), `TlG40Lens` (LENS root ≤ 10), `TlG40Dists` (DISTS
  root ≤ 8);
* invariant gaps `TlG3` (CODELENS `distcode` in `codes`), `LnG42` (= `Dx.DxG50`);
* open `LnFastHeadOK` (spec-level: `inflate_fast`'s frozen post back into the shared head);
* the LENEXT continuation (`LnLenextStep`).
`LnFinalGlueHyps`: the same with the header agent's `Dx.DxOpen` replacing `LnG42` and the
continuation (`ln_lenext_of_dx`).

## Hand-off (current state of the `InflateMainTbl*` / `InflateMainLen*` files)

Proved this round: the generic second-level lookup `Tbl.tl_vc_link_block` / `Tbl.tl_vc_sub_loop`
(`InflateMainTblSubLoop`, no `Dx` dependency), LEN item 134 (`ln_len_sub`), the fast path's
`RESTORE` + call (`ln_vc_fast_call`) + `LOAD` / `if (mode == TYPE) back = -1` / `break`
(`ln_fast_post`), and the callee precondition (`ln_fast_pre`).
Open: `LnFastHeadOK` — from `FrozenInflateFastPost` (`InflateFastPost` + `LocalEffect` on
`strm[0,12)+[24,36)+[48,56)`, `out[put, put+left)`, `state[8,12)+[96,108)`) to the `LOAD` reads,
`IfCore` with `loadRegs` and `{restoreFields rv sf with mode, shold, sbits}`, and the shared head.
Plan: unpack the post (args fix `strm`, `state`, `next_out = put`, `avail_out = left`);
`ln_split3` (`InflateMainLenFastE`) factors the effect into `MemMutRange` on `sb [soff, soff+56)`,
`ob [po, po+left)`, `st [8,108)` + `ROExt`; `IfCore.step_sb_mut` / `step_out_mut` /
`step_st_mut` (with `IfStateAt` from `ln_rd_eff_b` for the fields outside `[8,12)`, `[96,108)`) /
`step_roExt`; `with_regs` (`IfInBuf` / `IfOutBuf` from the post's `next_in'` / `next_out'`
relations and its `Readable` / `Writable` clauses; `out = availOut0` from the ghost); invariant
from the post's `InflateStateInv` preservation; `IfMsgOk`: unchanged `msg` off BAD, `LnG8` on BAD;
`IfLeaveFacts.step` (all three modes are `≥ 16181`; totals unchanged by the post); measure from
`mode' ∈ {LEN, TYPE} → 8 * avail_in' + bits' < 8 * avail_in + bits` with `avail_out' ≤ avail_out`
(BAD: measure 0); TYPE's `back = -1` store via `lnInv_rebuild_back` (no mode clause at TYPE).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

structure LnFinalHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  g42 : LnG42 ctx
  fastHead : LnFastHeadOK ctx strict
  lenext : ∃ rest : List AnnStmt, AnnStmt.eraseList rest = ifSwitchList.drop 143 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp → LnLenextStep ctx strict (ctx.contracts strict) n kp rest

theorem LnFinalHyps.to2 {ctx : IfCtx} {strict : Bool} (H : LnFinalHyps ctx strict) : LnArmHyps2 ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.g42, ln_fast_pre, ln_fast_post H.fastHead, H.lenext⟩

theorem tla_lenlens_fin {ctx : IfCtx} {strict : Bool} (H : LnFinalHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := tla_lenlens_final H.to2
theorem tla_codelens_fin {ctx : IfCtx} {strict : Bool} (H : LnFinalHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := tla_codelens_final H.to2
theorem lna_len__fin {ctx : IfCtx} {strict : Bool} (H : LnFinalHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := lna_len__final H.to2
theorem lna_len_fin {ctx : IfCtx} {strict : Bool} (H : LnFinalHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := lna_len_final H.to2
theorem lna_lit_fin {ctx : IfCtx} {strict : Bool} (_H : LnFinalHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 170) 16205 := lna_lit

structure LnFinalGlueHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  dx : DxOpen ctx strict
  fastHead : LnFastHeadOK ctx strict

theorem LnFinalGlueHyps.toFinal {ctx : IfCtx} {strict : Bool} (H : LnFinalGlueHyps ctx strict) :
    LnFinalHyps ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.dx.g50, H.fastHead, ln_lenext_of_dx H.dx⟩

end Zlib.Proof.InflateMain.Len

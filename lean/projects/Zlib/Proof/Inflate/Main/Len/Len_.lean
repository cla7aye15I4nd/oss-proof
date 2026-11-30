import Zlib.Proof.Inflate.Main.Len.LitStep

/-!
# `Zlib.Proof.InflateMainLenLen_` — `case LEN_: state->mode = LEN;` (item 129), falling into LEN

`ln_len__body`: from the shared head in mode LEN_ (`ifMeas ≤ n`), `state->mode = LEN;` followed by
the LEN continuation `restLen` (erasing to `ifSwitchList.drop 130`, i.e. `case LEN:` onwards).
`lna_len_`: the LEN_ arm, given the LEN continuation (`LnLenStep`, open: the LEN case).

## Hand-off (round 1 state; the current hand-off is in `InflateMainTblFull`)

Proved (0 sorry): `lna_lit` (LIT arm, no hypotheses, `InflateMainLenLitStep`);
`tla_lenlens_G40` / `tl_lenlens_step_G40` (LENLENS arm / TABLE fall-through, `InflateMainTblFacts`)
modulo `TlG40` (gap G40) and the CODELENS continuation `TlCodelensStep`; `lna_len_` modulo the LEN
continuation `LnLenStep`.  Reusable: `tl_head_step` / `tl_head_mk` (shared head across state-only
steps in modes 16197..16205), `tl_leave_nb` (NEEDBITS exit), `tlInv_of_mid`, `tlInv_rebuild`,
`ln_inv_mode_len` (InflateStateInv transports), `tl_vc_codes_call` (inflate_table call VC, generalise
`.lit 19` / `CODES` for LENS / DISTS), `tl_split` / `tl_rd_eff` (frozen LocalEffect → MemMutRange +
ROExt), `tl_stateAt_unique`, `ln_vc_left0`, `ln_vc_left_dec`, `ln_vc_lit_store`.
Next, in order: CODELENS (`TlCodelensStep`: port `InfbackModesTable16..30`; decode loop invariant
must carry `IfHead` in mode 16198 because PULLBYTE leaves; LENS / DISTS calls via a generalised
`tl_vc_codes_call` and `tl_split`; G3 is closed on the LENLENS→CODELENS path by the extra
`lencode = codes` argument but is still open for resumed CODELENS entries), LEN (`LnLenStep`),
LENEXT, DIST, DISTEXT, MATCH.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- **Open** (hand-off): the LEN case (`case LEN:` onwards) from the shared head in mode LEN. -/
def LnLenStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (restLen : List AnnStmt) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16200 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s restLen

def lnLen_Ann (restLen : List AnnStmt) : List AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "mode") (.var "LEN")) :: restLen

theorem ln_erase_len_ {restLen : List AnnStmt} (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130) :
    AnnStmt.eraseList (lnLen_Ann restLen) = ifSwitchList.drop 129 := by
  unfold lnLen_Ann
  rw [AnnStmt.eraseList_cons, hr]
  rfl

theorem ifMeasOf_len_eq (l h b : Nat) : ifMeasOf 16200 l h b = ifMeasOf 16199 l h b := by
  simp [ifMeasOf, ifTerminal, ifRank, M_DONE, M_HEAD, M_CHECK, M_LENGTH, M_TYPE, M_TYPEDO, M_COPY_,
    M_COPY]

theorem ln_len__body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {a : AnnStmt} {tl : List AnnStmt} (hlen : LnLenStep ctx strict contracts n kp (a :: tl))
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16199)
    (hn : strict = true → ifMeas ctx s ≤ n) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (lnLen_Ann (a :: tl)) := by
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold lnLen_Ann
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode_mut hc rfl rfl
    (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
    (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN) (by decide) (fun s' hc' _ hr hs hmut => ?_)
  rcases s' with ⟨r', st', m', os'⟩
  simp only at hr hs
  subst hr hs
  dsimp only
  have hle := hc.in_buf.1
  have hinv' := ln_inv_mode_len hh.inv hmut (by rw [hc.readNat_mode, hmode]) (by decide)
    (by rw [hc'.readNat_mode]; rfl) (Or.inr rfl)
  have hg' : IfGhost ctx rv { sf with mode := BitVec.ofNat 32 16200 } := by
    refine ⟨fun hm0' hb0' hhv => ?_, fun hlt => ?_⟩
    · have := (hh.ghost.noInput hm0' hb0' hhv).2.2
      rw [hmode] at this; unfold M_HEAD M_TYPEDO at this; omega
    · have := hh.ghost.outReset hlt
      rw [hmode] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
  have hh' := IfHead.step_nonExtra (hent := by dsimp only; decide) hh hc' hinv' hg'
    (IfMsgOk.of_pres hh.msg (hmut.2.1 _ ctx.sb_ne_st)
      (fun b blk hb hk => hmut.2.1 b (hc.glob_ne_st hb hk)))
    (fun _ => hh.ret0 (by rw [hmode]; decide)) rfl ⟨by dsimp only; decide, by dsimp only; decide⟩
    (fun b hb => hmut.2.1 b (hh.headBlk_ok hb).2.1)
    (IfLeaveFacts.step_oth hh.lf hh.core (Or.inl (by dsimp only; decide)) rfl
      (IfTotals.of_sb_eq hh.lf.2.2 (hmut.2.1 _ ctx.sb_ne_st)) id (fun b _ _ hb => hmut.2.1 b hb)
      (readField?_congr_block _ (hmut.2.1 _ ctx.sb_ne_st)))
  refine hlen rv _ sv _ hh' rfl (fun hs => ?_)
  rw [hc'.ifMeas_eq']
  have := hn hs
  rw [hc.ifMeas_eq', hmode] at this
  show ifMeasOf 16200 _ _ _ ≤ n
  rw [ifMeasOf_len_eq]; exact this

/-- The LEN_ arm (entry at `case LEN_:`, switch item 128), given the LEN continuation. -/
theorem lna_len_ {ctx : IfCtx} {strict : Bool} {restLen : List AnnStmt}
    (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenStep ctx strict (ctx.contracts strict) n kp restLen) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := by
  cases restLen with
  | nil =>
    have := congrArg List.length hr
    rw [List.length_drop, ifSwitchList_length] at this
    exact absurd this (by decide)
  | cons a tl =>
    exact IfArmOK.of_list (lnLen_Ann (a :: tl)) (ln_erase_len_ hr)
      (fun n kp _ _ _ _ hK hR hh hm hn =>
        ln_len__body (hlen n kp hK hR) hh hm (fun hs => Nat.le_of_eq (hn hs).symm))

end Zlib.Proof.InflateMain.Len

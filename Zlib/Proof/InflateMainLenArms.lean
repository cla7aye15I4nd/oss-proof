import Zlib.Proof.InflateMainTblArms
import Zlib.Proof.InflateMainLenTailB

/-!
# `Zlib.Proof.InflateMainLenArms` — the LEN_ / LEN / CODELENS / LENLENS arms, current state

LEN items 131 (fast-path test), 132 (`back = 0`, `ln_len_tail_a`) and 133 (first-level decode loop,
`ln_len_tail_b`) are proved; open are `LnLenFastVC` (the `inflate_fast` path body), `LnLenTail2VC`
(items 134..142) and the LENEXT continuation `LnLenextStep`.  Gap clauses: `TlG40` (CODES),
`TlG40Lens`, `TlG40Dists` (callee), `TlG3`, `LnG42` (invariant).  `LnG8` / `LnG31` state the
`inflate_fast` corrections (`InflateMainPostRest.lean`) for the fast path.

## Hand-off (superseded by the hand-off in `InflateMainLenArms2`)

* Closed: `lna_lit` (16205); CODELENS decode loop incl. repeat arms (`tl_cdlBodyFull_vc`,
  `InflateMainTblArm*`); CODELENS tables 117..125 (`tl_cdl_tables`, `InflateMainTblLens1..6`);
  LEN items 131 (`ln_vc_fast_if`), 132 (`ln_len_tail_a`), 133 (`ln_len_tail_b`).
* Gap clauses (hypotheses of the arms): `TlG40` (CODES root/used), `TlG40Lens` (LENS root ≤ 10),
  `TlG40Dists` (DISTS root ≤ 8) — callee; `TlG3` (CODELENS `distcode` in `codes`) and `LnG42`
  (`distcode` table ends inside `codes`) — invariant.  `LnG8` / `LnG31` are stated for the fast path.
* Open: `LnLenFastVC` (RESTORE / `inflate_fast` / LOAD / `back = -1`; `vc_restore_inv` in
  `InflateMainLeave1`, contract `IfCtx.hasContract_fast`, post's state footprint is `[8,12)` +
  `[96,108)` only); `LnLenTail2VC` (items 134..142: second-level loop — port
  `InfbackModesLen13..22`; then `DROPBITS`, `back +=` (`Dx.dx_vc_back_add`), `length`, the
  LIT / TYPE / BAD exits, `extra`, `mode = LENEXT`; invariant across these stores:
  `lnInv_rebuild_dec` (`InflateMainLenInvB`), tables via `ln_ctv_*` (`InflateMainLenInvLow`)).
* Shared candidates: `ln_ctv_of_mut_disjoint`, `ln_ctv_codes_of_mut`, `tl_ctv_of_reads`,
  `tl_roext_mmr`, `tl_split`, `tl_rd_eff`, `tl_vc_table_call`, `tl_table_pre`, `lnInv_rebuild_back`,
  `lnInv_rebuild_dec`, `tl_bad_head_tbl`, `tl_head_regs`, `tl_vc_root_loop`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- Gap G8 (callee, `inflate_fast`): on the BAD exit `strm->msg` is a fresh read-only global block. -/
def LnG8 (ctx : IfCtx) : Prop :=
  ∀ m os args rv m' os' sb soff stBid,
    FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args rv m' os' →
    args.head? = some (.ptr sb soff) →
    readField? ctx.prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0) →
    readNatField? ctx.prog.tags m' (.ptr stBid 0) "inflate_state" "mode" = some 16209 →
    ∃ mb blk, readField? ctx.prog.tags m' (.ptr sb soff) "z_stream_s" "msg" = some (.ptr mb 0) ∧
      m'.blocks mb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ (m.blocks mb).isNone = true

/-- Gap G31 (callee, `inflate_fast`): no output produced ⇒ output block unchanged. -/
def LnG31 (ctx : IfCtx) : Prop :=
  ∀ m os args rv m' os' sb soff ob ooff availOut,
    FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args rv m' os' →
    args.head? = some (.ptr sb soff) →
    readField? ctx.prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) →
    readNatField? ctx.prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? ctx.prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    m'.blocks ob = m.blocks ob

/-- The LEN tail as proved so far. -/
def lnTail0 (ctx : IfCtx) (strict : Bool) (tail2 : List AnnStmt) : List AnnStmt :=
  lnT132 :: tlRootLoop ctx strict "lencode" "lenbits" :: tail2

theorem ln_erase_tail0 {ctx : IfCtx} {strict : Bool} {tail2 : List AnnStmt}
    (h2 : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9) :
    AnnStmt.eraseList (lnTail0 ctx strict tail2) = (ifSwitchList.drop 132).take 11 :=
  ln_erase_tail_a (ln_erase_tail_b h2)

theorem ln_tail0_vc {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {tail2 : List AnnStmt}
    (hG42 : LnG42 ctx) (h2 : LnLenTail2VC ctx strict contracts tail2) :
    LnLenTailVC ctx strict contracts (lnTail0 ctx strict tail2) :=
  ln_len_tail_a hG42 (ln_len_tail_b h2)

/-- **LEN arm** (16200). -/
theorem lna_len_arm {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail2 rest : List AnnStmt}
    (hG42 : LnG42 ctx)
    (hf : fast.erase = lnFastBodyRaw) (h2e : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (h2 : LnLenTail2VC ctx strict (ctx.contracts strict) tail2)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (lnTail0 ctx strict tail2 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 :=
  lna_len hf (ln_erase_tail0 h2e) hr hfast hnoF (ln_tail0_vc hG42 h2) hnoT hlx

/-- **LEN_ arm** (16199). -/
theorem lna_len__arm {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail2 rest : List AnnStmt}
    (hG42 : LnG42 ctx)
    (hf : fast.erase = lnFastBodyRaw) (h2e : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (h2 : LnLenTail2VC ctx strict (ctx.contracts strict) tail2)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (lnTail0 ctx strict tail2 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 :=
  lna_len__full hf (ln_erase_tail0 h2e) hr hfast hnoF (ln_tail0_vc hG42 h2) hnoT hlx

/-- **CODELENS arm** (16198). -/
theorem tla_codelens_arm2 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail2 rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx) (hG42 : LnG42 ctx)
    (hf : fast.erase = lnFastBodyRaw) (h2e : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (h2 : LnLenTail2VC ctx strict (ctx.contracts strict) tail2)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (lnTail0 ctx strict tail2 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 :=
  tla_codelens_arm hbud hGL hGD hG3 hf (ln_erase_tail0 h2e) hr hfast hnoF (ln_tail0_vc hG42 h2) hnoT hlx

/-- **LENLENS arm** (16197). -/
theorem tla_lenlens_arm2 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail2 rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx) (hG42 : LnG42 ctx)
    (hf : fast.erase = lnFastBodyRaw) (h2e : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (h2 : LnLenTail2VC ctx strict (ctx.contracts strict) tail2)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (lnTail0 ctx strict tail2 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 :=
  tla_lenlens_arm hbud hG hGL hGD hG3 hf (ln_erase_tail0 h2e) hr hfast hnoF (ln_tail0_vc hG42 h2) hnoT hlx

end Zlib.Proof.InflateMain.Len

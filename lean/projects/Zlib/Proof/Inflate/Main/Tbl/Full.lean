import Zlib.Proof.Inflate.Main.Tbl.ArmD
import Zlib.Proof.Inflate.Main.Tbl.CdlE
import Zlib.Proof.Inflate.Main.Len.A

/-!
# `Zlib.Proof.InflateMainTblFull` — CODELENS / LENLENS with the decode body closed

The CODELENS decode body (`tlCdlBody` with the repeat chain `tlRepChain … tlArm16`) is proved;
what remains open is `TlCdlTablesVC` (the LENS / DISTS `inflate_table` calls, items 117..125) and,
through `lnLenRest`, the LEN pieces `LnLenFastVC`, `LnLenTailVC` and the LENEXT continuation
`Zlib.Proof.InflateMain.Len.LnLenextStep`.

## Hand-off (round-2 state; superseded by the hand-off in `InflateMainLenArms`)

Arms: `lna_lit` (16205) closed. `tla_codelens_full` (16198) and `tla_lenlens_closed` (16197; also
needs `TlG40`) are closed except for:
* `TlCdlTablesVC` (`InflateMainTblCdlD`): items 117..125, `inflate_table(LENS…)` / `(DISTS…)` with their
  BAD exits.  Plan: generalise `tl_vc_codes_call` (`InflateMainTblCall`) over the type literal,
  `lens` offset and count expression; `tl_split` / `tl_rd_eff` for the post; G40-style clauses for
  LENS (stored root 9 → `lenbits ≤ 9`) and DISTS (stored 6 → `distbits ≤ 6`).
* the LEN pieces (`InflateMainLenA`): `LnLenFastVC` (the `inflate_fast` path body; G8 to be
  carried as a named clause on the callee) and `LnLenTailVC` (items 132..142).  Blocker for the
  tail: `state->back = 0` / `back += …` / `length` / `extra` writes need `InflateStateInv`
  across a store at `state[8316,8320)` etc.; `Dx.dxInvStep` does this given `htab`, which needs a
  `CodeTableValid.of_mut_low` counterpart for tables lying *below* the written range plus the
  `lcount + dcount ≤ 1444` layout of `codes` — a shared lemma.  `tl_vc_root_loop`
  (`InflateMainTblRoot`) is the first-level decode loop for item 133 (instantiate with
  `"lencode"` / `"lenbits"`, table from the 16199 clause, `R := lenbits ≤ 10`).
* `LnLenextStep` (top of `InflateMainLenA`) is the LENEXT continuation owned by the Dx agent.
`lna_len` (16200) and `lna_len_` (16199, via `ln_len_step`) are delivered modulo the same LEN pieces.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

/-- The fully annotated CODELENS decode body. -/
def tlCdlBodyFull (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  tlCdlBody ctx strict (tlCdlElse ctx strict (tlRepChain ctx strict (tlArm16 ctx strict)))

theorem tl_erase_cdlBodyFull (ctx : IfCtx) (strict : Bool) :
    (tlCdlBodyFull ctx strict).erase = tlCdlBodyRaw :=
  tl_erase_cdlBody ctx strict (tl_erase_cdlElse ctx strict (tl_erase_repChain ctx strict (tl_erase_arm16 ctx strict)))

theorem tl_cdlBodyFull_nolbl (ctx : IfCtx) (strict : Bool) :
    ∀ lbl, AnnStmt.annHasLabel lbl (tlCdlBodyFull ctx strict) = false :=
  tl_cdlBody_nolbl ctx strict (tl_cdlElse_nolbl ctx strict (tl_repChain_nolbl ctx strict (tl_arm16_nolbl ctx strict)))

theorem tl_cdlBodyFull_vc {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} :
    TlCdlBodyVC ctx strict contracts (tlCdlBodyFull ctx strict) :=
  tl_cdl_body_vc (tl_cdlElse_nolbl ctx strict (tl_repChain_nolbl ctx strict (tl_arm16_nolbl ctx strict)))
    (tl_cdl_rep_vc tl_rep_arms_closed)

theorem ln_lenRest_nolbl {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (lnLenRest fast tail0 rest) = false := by
  intro lbl
  show (AnnStmt.annHasLabel lbl (.caseStmt 16200 .nop) ||
    (AnnStmt.annHasLabel lbl (.ifStmt lnFastCond fast none) ||
      AnnStmt.annHasLabelList lbl (tail0 ++ rest))) = false
  rw [hnoT]
  simp [AnnStmt.annHasLabel, hnoF]

/-- **CODELENS arm**, decode body closed; open: tables, and the LEN pieces. -/
theorem tla_codelens_full {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (htab : TlCdlTablesVC ctx strict (ctx.contracts strict))
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 :=
  tla_codelens (tl_erase_cdlBodyFull ctx strict) (tl_cdlBodyFull_nolbl ctx strict) tl_cdlBodyFull_vc htab
    (ln_erase_lenRest hf ht hr) (ln_lenRest_nolbl hnoF hnoT)
    (fun n kp hK hR => ln_len_step hK hfast hnoF htail hnoT (hlx n kp hK hR))

/-- **LENLENS arm** with CODELENS plugged in (needs `TlG40`). -/
theorem tla_lenlens_closed {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (htab : TlCdlTablesVC ctx strict (ctx.contracts strict))
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 :=
  tla_lenlens_full hbud hG (tl_erase_cdlBodyFull ctx strict) (tl_cdlBodyFull_nolbl ctx strict)
    tl_cdlBodyFull_vc htab (ln_erase_lenRest hf ht hr) (ln_lenRest_nolbl hnoF hnoT)
    (fun n kp hK hR => ln_len_step hK hfast hnoF htail hnoT (hlx n kp hK hR))

/-- **LEN_ arm** (`case LEN_: state->mode = LEN;` falling into LEN). -/
theorem lna_len__full {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 :=
  lna_len_ (ln_erase_lenRest hf ht hr)
    (fun n kp hK hR => ln_len_step hK hfast hnoF htail hnoT (hlx n kp hK hR))

end Zlib.Proof.InflateMain.Tbl

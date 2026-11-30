import Zlib.Proof.Inflate.Main.Tbl.Full
import Zlib.Proof.Inflate.Main.Tbl.Lens6

/-!
# `Zlib.Proof.InflateMainTblArms` — CODELENS / LENLENS arms with the tables closed

`tla_codelens_arm`, `tla_lenlens_arm`: as `tla_codelens_full` / `tla_lenlens_closed`, with
`TlCdlTablesVC` discharged by `tl_cdl_tables` (callee gaps `TlG40Lens`, `TlG40Dists`; invariant gap
`TlG3`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

theorem tla_codelens_arm {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx)
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 :=
  tla_codelens_full (tl_cdl_tables (ctx.hasContract_table strict hbud) hGL hGD hG3)
    hf ht hr hfast hnoF htail hnoT hlx

theorem tla_lenlens_arm {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx)
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 :=
  tla_lenlens_closed hbud hG (tl_cdl_tables (ctx.hasContract_table strict hbud) hGL hGD hG3)
    hf ht hr hfast hnoF htail hnoT hlx

end Zlib.Proof.InflateMain.Tbl

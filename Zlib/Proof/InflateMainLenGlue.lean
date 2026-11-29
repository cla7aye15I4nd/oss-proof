import Zlib.Proof.InflateMainLenAll
import Zlib.Proof.InflateMainDxAll

/-!
# `Zlib.Proof.InflateMainLenGlue` — the LENEXT continuation from the header agent's
`Dx.dx_lenext_chain'`

`Dx.DxLenextStep` is `Dx.DxModeStep … 16201`, definitionally `LnLenextStep`.  With it the arms need
`LnGlueHyps`: `hbud`, `TlG40`, `TlG40Lens`, `TlG40Dists`, `TlG3`, the header agent's `DxOpen`
(`DxG50` = `LnG42`, and its open `DxMatchLoopVC`), and the open `LnLenFastVC`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

theorem ln_lenext_of_dx {ctx : IfCtx} {strict : Bool} (h : DxOpen ctx strict) :
    ∃ rest : List AnnStmt, AnnStmt.eraseList rest = ifSwitchList.drop 143 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) ∧
      ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp → LnLenextStep ctx strict (ctx.contracts strict) n kp rest :=
  dx_lenext_chain' h

structure LnGlueHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  dx : DxOpen ctx strict
  fast : ∃ fast : AnnStmt, fast.erase = lnFastBodyRaw ∧ (∀ lbl, AnnStmt.annHasLabel lbl fast = false) ∧
    LnLenFastVC ctx strict (ctx.contracts strict) fast

theorem LnGlueHyps.toArm {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps ctx strict) : LnArmHyps ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.dx.g50, H.fast, ln_lenext_of_dx H.dx⟩

theorem tla_lenlens_glue {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := tla_lenlens_all H.toArm
theorem tla_codelens_glue {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := tla_codelens_all H.toArm
theorem lna_len__glue {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := lna_len__all H.toArm
theorem lna_len_glue {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := lna_len_all H.toArm

end Zlib.Proof.InflateMain.Len

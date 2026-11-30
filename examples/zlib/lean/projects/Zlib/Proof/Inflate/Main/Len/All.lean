import Zlib.Proof.Inflate.Main.Len.Arms2
import Zlib.Proof.Inflate.Main.Len.Sub

/-!
# `Zlib.Proof.InflateMainLenAll` — LENLENS / CODELENS / LEN_ / LEN / LIT arms, uniform hypotheses

(The summary is a `Len` file, not `InflateMainTblAll`, because it imports the `Dx` lemmas
used by the LEN tail, and no `InflateMainTbl*` file may import a `Dx` file.)

`LnArmHyps ctx strict` bundles every remaining hypothesis:
* `hbud` (the call contracts' budget side condition);
* callee gaps `TlG40` (CODES), `TlG40Lens`, `TlG40Dists`;
* invariant gaps `TlG3`, `LnG42` (= `Dx.DxG50`);
* open: the `inflate_fast` path body `LnLenFastVC`;
* the LENEXT continuation `LnLenextStep` on a list `rest` erasing to `ifSwitchList.drop 143`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

structure LnArmHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  g42 : LnG42 ctx
  fast : ∃ fast : AnnStmt, fast.erase = lnFastBodyRaw ∧ (∀ lbl, AnnStmt.annHasLabel lbl fast = false) ∧
    LnLenFastVC ctx strict (ctx.contracts strict) fast
  lenext : ∃ rest : List AnnStmt, AnnStmt.eraseList rest = ifSwitchList.drop 143 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp → LnLenextStep ctx strict (ctx.contracts strict) n kp rest

theorem tla_lenlens_all {ctx : IfCtx} {strict : Bool} (H : LnArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := by
  obtain ⟨fast, hf, hnoF, hfast⟩ := H.fast
  obtain ⟨rest, hr, hnoR, hlx⟩ := H.lenext
  exact tla_lenlens_arm3 H.bud H.g40 H.g40lens H.g40dists H.g3 H.g42 ln_len_sub hf hr hfast hnoF hnoR hlx

theorem tla_codelens_all {ctx : IfCtx} {strict : Bool} (H : LnArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := by
  obtain ⟨fast, hf, hnoF, hfast⟩ := H.fast
  obtain ⟨rest, hr, hnoR, hlx⟩ := H.lenext
  exact tla_codelens_arm3 H.bud H.g40lens H.g40dists H.g3 H.g42 ln_len_sub hf hr hfast hnoF hnoR hlx

theorem lna_len__all {ctx : IfCtx} {strict : Bool} (H : LnArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := by
  obtain ⟨fast, hf, hnoF, hfast⟩ := H.fast
  obtain ⟨rest, hr, hnoR, hlx⟩ := H.lenext
  exact lna_len__arm3 H.g42 ln_len_sub hf hr hfast hnoF hnoR hlx

theorem lna_len_all {ctx : IfCtx} {strict : Bool} (H : LnArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := by
  obtain ⟨fast, hf, hnoF, hfast⟩ := H.fast
  obtain ⟨rest, hr, hnoR, hlx⟩ := H.lenext
  exact lna_len_arm3 H.g42 ln_len_sub hf hr hfast hnoF hnoR hlx

theorem lna_lit_all {ctx : IfCtx} {strict : Bool} (_H : LnArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 170) 16205 := lna_lit

end Zlib.Proof.InflateMain.Len

import Zlib.Proof.InflateMainLenFinal
import Zlib.Proof.InflateMainLenFastH

/-!
# `Zlib.Proof.InflateMainLenTblAll` — LENLENS / CODELENS / LEN_ / LEN / LIT arms (summary)

(Named `Len…` rather than `InflateMainTblAll`: it imports the header agent's `Dx` files, and no
`InflateMainTbl*` file may import a `Dx` file.)

Uniform hypothesis list `TlArmHyps ctx strict`:
* `bud` — `strict = true → ctx.osIn.readBudget.isSome = true` (the frozen contracts' side condition);
* callee gaps `TlG40` (CODES), `TlG40Lens` (LENS root ≤ 10), `TlG40Dists` (DISTS root ≤ 8),
  `LnG8` (`inflate_fast`'s BAD message is a fresh read-only global);
* invariant gaps `TlG3` (CODELENS `distcode` in `codes`), `Dx.DxG50` (= `LnG42`).
The LENEXT continuation is the header agent's `Dx.dx_lenext_chain_g50`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

structure TlArmHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g8 : LnG8 ctx
  g3 : TlG3 ctx
  g50 : DxG50 ctx

theorem TlArmHyps.toFinal {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) : LnFinalHyps ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.g50, ln_fast_head H.g8, dx_lenext_chain_g50 H.g50⟩

theorem tla_lenlens_ok {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := tla_lenlens_fin H.toFinal
theorem tla_codelens_ok {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := tla_codelens_fin H.toFinal
theorem lna_len__ok {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := lna_len__fin H.toFinal
theorem lna_len_ok {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := lna_len_fin H.toFinal
theorem lna_lit_ok {ctx : IfCtx} {strict : Bool} (_H : TlArmHyps ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 170) 16205 := lna_lit

end Zlib.Proof.InflateMain.Len

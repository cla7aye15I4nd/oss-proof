import Zlib.Proof.InflateMainLenFinal
import Zlib.Proof.InflateMainLenFastH
import Zlib.Proof.InflateMainTblG40
import Zlib.Proof.InflateMainTblG3

/-!
# `Zlib.Proof.InflateMainLenTblAll` — LENLENS / CODELENS / LEN_ / LEN / LIT arms (summary)

(Named `Len…` rather than `InflateMainTblAll`: it imports the header agent's `Dx` files, and no
`InflateMainTbl*` file may import a `Dx` file.)

Uniform hypothesis list `TlArmHyps ctx strict`:
* `bud` — `strict = true → ctx.osIn.readBudget.isSome = true` (the frozen contracts' side condition);
* callee gap `LnG31` (`inflate_fast` with `avail_out` unchanged leaves the output block unchanged).
Callee gap `LnG8` is `ln_g8` (the Phase 2a `inflate_fast` BAD clause).
Discharged from the refrozen specs: `TlG40` / `TlG40Lens` / `TlG40Dists` (`tl_g40*`,
`InflateTablePost.codes_bounds` / `lens_bounds` / `dists_bounds`), `TlG3` (`tl_g3`, the mode-16198
`distcode = codes` clause), `Dx.DxG50` (`Dx.dx_g50`, the guarded 16199..16205 layout clause).
The LENEXT continuation is the header agent's `Dx.dx_lenext_chain` (hypothesis-free).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

structure TlArmHyps (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g31 : LnG31 ctx

theorem TlArmHyps.toFinal {ctx : IfCtx} {strict : Bool} (H : TlArmHyps ctx strict) : LnFinalHyps ctx strict :=
  ⟨H.bud, tl_g40 ctx, tl_g40_lens ctx, tl_g40_dists ctx, tl_g3 ctx, dx_g50 ctx, ln_fast_head H.g31,
    dx_lenext_chain⟩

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

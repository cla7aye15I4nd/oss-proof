import Zlib.Proof.InflateMainLenGlue
import Zlib.Proof.InflateMainLenFastB

/-!
# `Zlib.Proof.InflateMainLenAll2` — the five arms with the fast path reduced to `LnFastPreOK` /
`LnFastPostVC`

`LnArmHyps2 ctx strict`: `hbud`; callee gaps `TlG40`, `TlG40Lens`, `TlG40Dists`; invariant gaps
`TlG3`, `LnG42`; open `LnFastPreOK` (spec-level) and `LnFastPostVC`; the LENEXT continuation.
`LnGlueHyps2`: the same with the header agent's `DxOpen` in place of `LnG42` + the continuation.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

structure LnArmHyps2 (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  g42 : LnG42 ctx
  fastPre : LnFastPreOK ctx
  fastPost : LnFastPostVC ctx strict (ctx.contracts strict)
  lenext : ∃ rest : List AnnStmt, AnnStmt.eraseList rest = ifSwitchList.drop 143 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl rest = false) ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp → LnLenextStep ctx strict (ctx.contracts strict) n kp rest

theorem LnArmHyps2.toArm {ctx : IfCtx} {strict : Bool} (H : LnArmHyps2 ctx strict) : LnArmHyps ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.g42,
    ⟨lnFastAnn, ln_erase_fast, ln_fast_nolbl, ln_fast_vc H.bud H.fastPre H.fastPost⟩, H.lenext⟩

theorem tla_lenlens_final {ctx : IfCtx} {strict : Bool} (H : LnArmHyps2 ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := tla_lenlens_all H.toArm
theorem tla_codelens_final {ctx : IfCtx} {strict : Bool} (H : LnArmHyps2 ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := tla_codelens_all H.toArm
theorem lna_len__final {ctx : IfCtx} {strict : Bool} (H : LnArmHyps2 ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := lna_len__all H.toArm
theorem lna_len_final {ctx : IfCtx} {strict : Bool} (H : LnArmHyps2 ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := lna_len_all H.toArm
theorem lna_lit_final {ctx : IfCtx} {strict : Bool} (_H : LnArmHyps2 ctx strict) :
    IfArmOK ctx strict (ifSwitchList.drop 170) 16205 := lna_lit

/-- With the header agent's LENEXT chain. -/
structure LnGlueHyps2 (ctx : IfCtx) (strict : Bool) : Prop where
  bud : strict = true → ctx.osIn.readBudget.isSome = true
  g40 : TlG40 ctx
  g40lens : TlG40Lens ctx
  g40dists : TlG40Dists ctx
  g3 : TlG3 ctx
  dx : DxOpen ctx strict
  fastPre : LnFastPreOK ctx
  fastPost : LnFastPostVC ctx strict (ctx.contracts strict)

theorem LnGlueHyps2.toArm2 {ctx : IfCtx} {strict : Bool} (H : LnGlueHyps2 ctx strict) : LnArmHyps2 ctx strict :=
  ⟨H.bud, H.g40, H.g40lens, H.g40dists, H.g3, H.dx.g50, H.fastPre, H.fastPost, ln_lenext_of_dx H.dx⟩

end Zlib.Proof.InflateMain.Len

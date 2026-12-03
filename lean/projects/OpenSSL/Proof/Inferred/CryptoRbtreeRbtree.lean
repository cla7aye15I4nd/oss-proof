import OpenSSL.Code.crypto.rbtree.«rbtree.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rbtree/rbtree.c`: bodies proved under an inferred footprint

`rbe_set`, `rbe_set_blackred`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRbtreeRbtree

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rbe_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rbe_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set.params.map (·.ty)
  retTy := OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "ossl_rbt_entry")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u32)

theorem rbe_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_rbt_entry") "rb_parent" = some (0, (.ptr (.structTy "ossl_rbt_entry"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_rbt_entry") "rb_left" = some (8, (.ptr (.structTy "ossl_rbt_entry"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_rbt_entry") "rb_right" = some (16, (.ptr (.structTy "ossl_rbt_entry"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_rbt_entry") "rb_color" = some (24, (.int .u32))) :
    PCMBodyValid prog cfg ext n "rbe_set" OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set (rbe_set_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rbe_set_blackred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rbe_set_blackred_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set_blackred.params.map (·.ty)
  retTy := OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set_blackred.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 24) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set_blackred.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 24) (.int .u32)

theorem rbe_set_blackred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_rbt_entry") "rb_color" = some (24, (.int .u32))) :
    PCMBodyValid prog cfg ext n "rbe_set_blackred" OpenSSL.CryptoRbtree.Rbtree.sourceTU_fn_rbe_set_blackred (rbe_set_blackred_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRbtreeRbtree

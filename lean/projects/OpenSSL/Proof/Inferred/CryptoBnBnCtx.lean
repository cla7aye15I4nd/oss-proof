import OpenSSL.Code.crypto.bn.«bn_ctx.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_ctx.c`: bodies proved under an inferred footprint

`BN_POOL_init`, `BN_STACK_init`, `ossl_bn_get_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnBnCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_POOL_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_POOL_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_POOL_init.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_POOL_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 28 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.int .u32) ∗
    PointsToAny tags g.1 (g.2 + 28) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_POOL_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item"))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.int .u32) ∗
    PointsToAny tags g.1 (g.2 + 28) (.int .u32)

theorem BN_POOL_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_pool") "head" = some (0, (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_pool") "current" = some (8, (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "bignum_pool") "tail" = some (16, (.ptr (.typedef "BN_POOL_ITEM" (.structTy "bignum_pool_item")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "bignum_pool") "used" = some (24, (.int .u32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "bignum_pool") "size" = some (28, (.int .u32))) :
    PCMBodyValid prog cfg ext n "BN_POOL_init" OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_POOL_init (BN_POOL_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_STACK_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_STACK_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_STACK_init.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_STACK_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.int .u32)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .u32) ∗
    PointsToAny tags g.1 (g.2 + 12) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_STACK_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.int .u32)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .u32) ∗
    PointsToAny tags g.1 (g.2 + 12) (.int .u32)

theorem BN_STACK_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_ctx_stack") "indexes" = some (0, (.ptr (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_ctx_stack") "depth" = some (8, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bignum_ctx_stack") "size" = some (12, (.int .u32))) :
    PCMBodyValid prog cfg ext n "BN_STACK_init" OpenSSL.CryptoBn.BnCtx.sourceTU_fn_BN_STACK_init (BN_STACK_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_bn_get_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_bn_get_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_ossl_bn_get_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnCtx.sourceTU_fn_ossl_bn_get_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnCtx.sourceTU_fn_ossl_bn_get_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_bn_get_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_ctx") "libctx" = some (64, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_bn_get_libctx" OpenSSL.CryptoBn.BnCtx.sourceTU_fn_ossl_bn_get_libctx (ossl_bn_get_libctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnBnCtx

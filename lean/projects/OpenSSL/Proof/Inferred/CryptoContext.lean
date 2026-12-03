import OpenSSL.Code.crypto.«context.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/context.c`: bodies proved under an inferred footprint

`ossl_lib_ctx_attach_ssl_conf_imodule`, `ossl_lib_ctx_detach_ssl_conf_imodule`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_lib_ctx_attach_ssl_conf_imodule`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_lib_ctx_attach_ssl_conf_imodule_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_attach_ssl_conf_imodule.params.map (·.ty)
  retTy := OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_attach_ssl_conf_imodule.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 160) (.ptr (.typedef "CONF_IMODULE" (.structTy "conf_imodule_st"))) g.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_attach_ssl_conf_imodule.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.ptr (.typedef "CONF_IMODULE" (.structTy "conf_imodule_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))

theorem ossl_lib_ctx_attach_ssl_conf_imodule_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_lib_ctx_st") "ssl_imod" = some (160, (.ptr (.typedef "CONF_IMODULE" (.structTy "conf_imodule_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "conf_imodule_st") "libctx" = some (8, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_lib_ctx_attach_ssl_conf_imodule" OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_attach_ssl_conf_imodule (ossl_lib_ctx_attach_ssl_conf_imodule_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `ossl_lib_ctx_detach_ssl_conf_imodule`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_lib_ctx_detach_ssl_conf_imodule_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_detach_ssl_conf_imodule.params.map (·.ty)
  retTy := OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_detach_ssl_conf_imodule.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_detach_ssl_conf_imodule.retTy rv⌝

theorem ossl_lib_ctx_detach_ssl_conf_imodule_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_lib_ctx_detach_ssl_conf_imodule" OpenSSL.Crypto.Context.sourceTU_fn_ossl_lib_ctx_detach_ssl_conf_imodule (ossl_lib_ctx_detach_ssl_conf_imodule_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoContext

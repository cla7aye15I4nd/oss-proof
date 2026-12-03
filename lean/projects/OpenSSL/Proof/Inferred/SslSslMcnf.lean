import OpenSSL.Code.ssl.«ssl_mcnf.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_mcnf.c`: bodies proved under an inferred footprint

`SSL_add_ssl_module`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslMcnf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_add_ssl_module`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_add_ssl_module_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslMcnf.sourceTU_fn_SSL_add_ssl_module.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslMcnf.sourceTU_fn_SSL_add_ssl_module.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslMcnf.sourceTU_fn_SSL_add_ssl_module.retTy rv⌝

theorem SSL_add_ssl_module_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_add_ssl_module" OpenSSL.Ssl.SslMcnf.sourceTU_fn_SSL_add_ssl_module (SSL_add_ssl_module_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslMcnf

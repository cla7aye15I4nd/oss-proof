import OpenSSL.Code.ssl.«tls_depr.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/tls_depr.c`: bodies proved under an inferred footprint

`ssl_hmac_get0_HMAC_CTX`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslTlsDepr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_hmac_get0_HMAC_CTX`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_hmac_get0_HMAC_CTX_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.TlsDepr.sourceTU_fn_ssl_hmac_get0_HMAC_CTX.params.map (·.ty)
  retTy := OpenSSL.Ssl.TlsDepr.sourceTU_fn_ssl_hmac_get0_HMAC_CTX.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.TlsDepr.sourceTU_fn_ssl_hmac_get0_HMAC_CTX.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))) g.2.2.2

theorem ssl_hmac_get0_HMAC_CTX_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_hmac_st") "old_ctx" = some (8, (.ptr (.typedef "HMAC_CTX" (.structTy "hmac_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ssl_hmac_get0_HMAC_CTX" OpenSSL.Ssl.TlsDepr.sourceTU_fn_ssl_hmac_get0_HMAC_CTX (ssl_hmac_get0_HMAC_CTX_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslTlsDepr

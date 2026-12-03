import Curl.Code.lib.vtls.«vtls_scache.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vtls/vtls_scache.c`: bodies proved under an inferred footprint

`cf_scache_session_expired`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVtlsVtlsScache

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_scache_session_expired`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def cf_scache_session_expired_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.VtlsScache.sourceTU_fn_cf_scache_session_expired.params.map (·.ty)
  retTy := Curl.LibVtls.VtlsScache.sourceTU_fn_cf_scache_session_expired.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.VtlsScache.sourceTU_fn_cf_scache_session_expired.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2.2)

theorem cf_scache_session_expired_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_ssl_session") "valid_until" = some (16, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "cf_scache_session_expired" Curl.LibVtls.VtlsScache.sourceTU_fn_cf_scache_session_expired (cf_scache_session_expired_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibVtlsVtlsScache

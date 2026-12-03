import OpenSSL.Code.crypto.thread.«internal.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/thread/internal.c`: bodies proved under an inferred footprint

`_ossl_get_avail_threads`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoThreadInternal

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_ossl_get_avail_threads`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def _ossl_get_avail_threads_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoThread.Internal.sourceTU_fn__ossl_get_avail_threads.params.map (·.ty)
  retTy := OpenSSL.CryptoThread.Internal.sourceTU_fn__ossl_get_avail_threads.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoThread.Internal.sourceTU_fn__ossl_get_avail_threads.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem _ossl_get_avail_threads_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "openssl_threads_st") "max_threads" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "openssl_threads_st") "active_threads" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "_ossl_get_avail_threads" OpenSSL.CryptoThread.Internal.sourceTU_fn__ossl_get_avail_threads (_ossl_get_avail_threads_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoThreadInternal

import OpenSSL.Code.crypto.async.arch.«async_posix.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/async/arch/async_posix.c`: bodies proved under an inferred footprint

`ASYNC_get_mem_functions`, `async_local_cleanup`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsyncArchAsyncPosix

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASYNC_get_mem_functions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASYNC_get_mem_functions_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_ASYNC_get_mem_functions.params.map (·.ty)
  retTy := OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_ASYNC_get_mem_functions.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ASYNC_stack_alloc_fn" (.fnPtr (.ptr .void) [(.ptr (.typedef "size_t" (.int .u64)))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "ASYNC_stack_free_fn" (.fnPtr .void [(.ptr .void)] false)) ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.typedef "ASYNC_stack_alloc_fn" (.fnPtr (.ptr .void) [(.ptr (.typedef "size_t" (.int .u64)))] false)) g.2.2.2.2.2.1 ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.typedef "ASYNC_stack_free_fn" (.fnPtr .void [(.ptr .void)] false)) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_ASYNC_get_mem_functions.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "ASYNC_stack_alloc_fn" (.fnPtr (.ptr .void) [(.ptr (.typedef "size_t" (.int .u64)))] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "ASYNC_stack_free_fn" (.fnPtr .void [(.ptr .void)] false)) ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.typedef "ASYNC_stack_alloc_fn" (.fnPtr (.ptr .void) [(.ptr (.typedef "size_t" (.int .u64)))] false)) g.2.2.2.2.2.1 ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.typedef "ASYNC_stack_free_fn" (.fnPtr .void [(.ptr .void)] false)) g.2.2.2.2.2.2

theorem ASYNC_get_mem_functions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hgv2 : (prog.fnStatics "ASYNC_get_mem_functions" ++ prog.globalEnv).lookup "stack_alloc_impl" = some (b2, (.typedef "ASYNC_stack_alloc_fn" (.fnPtr (.ptr .void) [(.ptr (.typedef "size_t" (.int .u64)))] false))))
    (hgv3 : (prog.fnStatics "ASYNC_get_mem_functions" ++ prog.globalEnv).lookup "stack_free_impl" = some (b3, (.typedef "ASYNC_stack_free_fn" (.fnPtr .void [(.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "ASYNC_get_mem_functions" OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_ASYNC_get_mem_functions (ASYNC_get_mem_functions_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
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

/-- `async_local_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def async_local_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_async_local_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_async_local_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_async_local_cleanup.retTy rv⌝

theorem async_local_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "async_local_cleanup" OpenSSL.CryptoAsyncArch.AsyncPosix.sourceTU_fn_async_local_cleanup (async_local_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsyncArchAsyncPosix

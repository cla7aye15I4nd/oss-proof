import OpenSSL.Code.crypto.«threads_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/threads_lib.c`: bodies proved under an inferred footprint

`OPENSSL_fork_child`, `OPENSSL_fork_parent`, `OPENSSL_fork_prepare`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoThreadsLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_fork_child`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_fork_child_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_child.params.map (·.ty)
  retTy := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_child.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_child.retTy rv⌝

theorem OPENSSL_fork_child_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_fork_child" OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_child (OPENSSL_fork_child_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_fork_parent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_fork_parent_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_parent.params.map (·.ty)
  retTy := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_parent.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_parent.retTy rv⌝

theorem OPENSSL_fork_parent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_fork_parent" OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_parent (OPENSSL_fork_parent_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_fork_prepare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_fork_prepare_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_prepare.params.map (·.ty)
  retTy := OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_prepare.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_prepare.retTy rv⌝

theorem OPENSSL_fork_prepare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_fork_prepare" OpenSSL.Crypto.ThreadsLib.sourceTU_fn_OPENSSL_fork_prepare (OPENSSL_fork_prepare_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoThreadsLib

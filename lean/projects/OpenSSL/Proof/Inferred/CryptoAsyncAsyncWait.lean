import OpenSSL.Code.crypto.async.«async_wait.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/async/async_wait.c`: bodies proved under an inferred footprint

`ASYNC_WAIT_CTX_get_status`, `ASYNC_WAIT_CTX_set_callback`, `ASYNC_WAIT_CTX_set_status`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsyncAsyncWait

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASYNC_WAIT_CTX_get_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASYNC_WAIT_CTX_get_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_get_status.params.map (·.ty)
  retTy := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_get_status.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_get_status.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ASYNC_WAIT_CTX_get_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "async_wait_ctx_st") "status" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ASYNC_WAIT_CTX_get_status" OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_get_status (ASYNC_WAIT_CTX_get_status_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASYNC_WAIT_CTX_set_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASYNC_WAIT_CTX_set_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_callback.params.map (·.ty)
  retTy := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ASYNC_callback_fn" (.fnPtr (.int .i32) [(.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ASYNC_callback_fn" (.fnPtr (.int .i32) [(.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void)

theorem ASYNC_WAIT_CTX_set_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "async_wait_ctx_st") "callback" = some (24, (.typedef "ASYNC_callback_fn" (.fnPtr (.int .i32) [(.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "async_wait_ctx_st") "callback_arg" = some (32, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ASYNC_WAIT_CTX_set_callback" OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_callback (ASYNC_WAIT_CTX_set_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASYNC_WAIT_CTX_set_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASYNC_WAIT_CTX_set_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_status.params.map (·.ty)
  retTy := OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_status.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_status.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem ASYNC_WAIT_CTX_set_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "async_wait_ctx_st") "status" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ASYNC_WAIT_CTX_set_status" OpenSSL.CryptoAsync.AsyncWait.sourceTU_fn_ASYNC_WAIT_CTX_set_status (ASYNC_WAIT_CTX_set_status_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsyncAsyncWait

import OpenSSL.Code.crypto.err.«err_blocks.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/err/err_blocks.c`: bodies proved under an inferred footprint

`err_get_slot`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoErrErrBlocks

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `err_get_slot`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def err_get_slot_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoErr.ErrBlocks.sourceTU_fn_err_get_slot.params.map (·.ty)
  retTy := OpenSSL.CryptoErr.ErrBlocks.sourceTU_fn_err_get_slot.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 900 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.1.toInt + 1 ∧ g.2.2.1.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 896) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 900) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoErr.ErrBlocks.sourceTU_fn_err_get_slot.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 896) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 900) (.int .i32)

theorem err_get_slot_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "err_state_st") "top" = some (896, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "err_state_st") "bottom" = some (900, (.int .i32))) :
    PCMBodyValid prog cfg ext n "err_get_slot" OpenSSL.CryptoErr.ErrBlocks.sourceTU_fn_err_get_slot (err_get_slot_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoErrErrBlocks

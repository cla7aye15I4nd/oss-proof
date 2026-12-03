import OpenSSL.Code.crypto.ec.«ecp_nistz256.c»
import OpenSSL.Proof.Inferred.CryptoEcEcpNistz256
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ecp_nistz256.c`: bodies that call functions

`is_equal`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoEcEcpNistz256

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_equal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `is_zero`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_equal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_equal.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_equal.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_equal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2)

theorem is_equal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "is_equal" ++ prog.globalEnv).lookup "is_zero" = none)
    (hce0 : enumConst? prog.tags "is_zero" = none)
    (hcp0 : prog.fnProtos "is_zero" = some ((OpenSSL.Proof.Inferred.CryptoEcEcpNistz256.is_zero_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoEcEcpNistz256.is_zero_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoEcEcpNistz256.is_zero_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "is_zero" (OpenSSL.Proof.Inferred.CryptoEcEcpNistz256.is_zero_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "is_equal" OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_equal (is_equal_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v4, v6, v1, v3, v5, v7⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoEcEcpNistz256

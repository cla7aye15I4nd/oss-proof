import OpenSSL.Code.crypto.poly1305.«poly1305.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/poly1305/poly1305.c`: bodies proved under an inferred footprint

`Poly1305_ctx_size`, `U8TOU32`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPoly1305Poly1305

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Poly1305_ctx_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Poly1305_ctx_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_Poly1305_ctx_size.params.map (·.ty)
  retTy := OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_Poly1305_ctx_size.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_Poly1305_ctx_size.retTy rv⌝

theorem Poly1305_ctx_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Poly1305_ctx_size" OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_Poly1305_ctx_size (Poly1305_ctx_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `U8TOU32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def U8TOU32_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_U8TOU32.params.map (·.ty)
  retTy := OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_U8TOU32.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_U8TOU32.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem U8TOU32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "U8TOU32" OpenSSL.CryptoPoly1305.Poly1305.sourceTU_fn_U8TOU32 (U8TOU32_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPoly1305Poly1305

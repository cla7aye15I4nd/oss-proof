import Libssh2.Code.src.«pem.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/pem.c`: bodies proved under an inferred footprint

`pem_hex_decode`, `pem_read_asn1_length`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Pem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pem_hex_decode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pem_hex_decode_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Pem.sourceTU_fn_pem_hex_decode.params.map (·.ty)
  retTy := Libssh2.Pem.sourceTU_fn_pem_hex_decode.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Pem.sourceTU_fn_pem_hex_decode.retTy rv⌝

theorem pem_hex_decode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pem_hex_decode" Libssh2.Pem.sourceTU_fn_pem_hex_decode (pem_hex_decode_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pem_read_asn1_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def pem_read_asn1_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Pem.sourceTU_fn_pem_read_asn1_length.params.map (·.ty)
  retTy := Libssh2.Pem.sourceTU_fn_pem_read_asn1_length.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Pem.sourceTU_fn_pem_read_asn1_length.retTy rv⌝

theorem pem_read_asn1_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pem_read_asn1_length" Libssh2.Pem.sourceTU_fn_pem_read_asn1_length (pem_read_asn1_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Libssh2.Proof.Inferred.Pem

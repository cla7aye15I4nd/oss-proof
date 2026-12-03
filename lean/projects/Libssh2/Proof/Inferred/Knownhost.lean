import Libssh2.Code.src.«knownhost.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/knownhost.c`: bodies proved under an inferred footprint

`knownhost_hex_value`, `knownhost_to_external`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Knownhost

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `knownhost_hex_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def knownhost_hex_value_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_knownhost_hex_value.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_knownhost_hex_value.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .i8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_knownhost_hex_value.retTy rv⌝

theorem knownhost_hex_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "knownhost_hex_value" Libssh2.Knownhost.sourceTU_fn_knownhost_hex_value (knownhost_hex_value_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `knownhost_to_external`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def knownhost_to_external_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_knownhost_to_external.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_knownhost_to_external.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2 ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.int .i32)
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_knownhost_to_external.retTy rv⌝

theorem knownhost_to_external_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "known_host") "external" = some (104, (.structTy "libssh2_knownhost")))
    (hfl1 : fieldLayout? prog.tags (.structTy "libssh2_knownhost") "magic" = some (0, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "libssh2_knownhost") "node" = some (8, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "libssh2_knownhost") "name" = some (16, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "known_host") "typemask" = some (44, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "known_host") "name" = some (24, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "libssh2_knownhost") "key" = some (24, (.ptr (.int .i8))))
    (hfl7 : fieldLayout? prog.tags (.structTy "known_host") "key" = some (64, (.ptr (.int .i8))))
    (hfl8 : fieldLayout? prog.tags (.structTy "libssh2_knownhost") "typemask" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "knownhost_to_external" Libssh2.Knownhost.sourceTU_fn_knownhost_to_external (knownhost_to_external_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v2, v5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred.Knownhost

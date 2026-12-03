import Libidn2.Code.lib.«lookup.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/lookup.c`: bodies proved under an inferred footprint

`set_default_flags`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libidn2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libidn2.Proof.Inferred.LibLookup

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_default_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def set_default_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libidn2.Lib.Lookup.sourceTU_fn_set_default_flags.params.map (·.ty)
  retTy := Libidn2.Lib.Lookup.sourceTU_fn_set_default_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Libidn2.Lib.Lookup.sourceTU_fn_set_default_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem set_default_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "IDN2_TRANSITIONAL" = some 4)
    (hgl0 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_TRANSITIONAL" = none)
    (hen1 : enumConst? prog.tags "IDN2_NONTRANSITIONAL" = some 8)
    (hgl1 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_NONTRANSITIONAL" = none)
    (hen2 : enumConst? prog.tags "IDN2_ALABEL_ROUNDTRIP" = some 2)
    (hgl2 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_ALABEL_ROUNDTRIP" = none)
    (hen3 : enumConst? prog.tags "IDN2_NO_TR46" = some 64)
    (hgl3 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_NO_TR46" = none)
    (hen4 : enumConst? prog.tags "IDN2_OK" = some 0)
    (hgl4 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_OK" = none)
    (hen5 : enumConst? prog.tags "IDN2_NO_ALABEL_ROUNDTRIP" = some 128)
    (hgl5 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_NO_ALABEL_ROUNDTRIP" = none)
    (hen6 : enumConst? prog.tags "IDN2_INVALID_FLAGS" = some (-209))
    (hgl6 : (prog.fnStatics "set_default_flags" ++ prog.globalEnv).lookup "IDN2_INVALID_FLAGS" = none) :
    PCMBodyValid prog cfg ext n "set_default_flags" Libidn2.Lib.Lookup.sourceTU_fn_set_default_flags (set_default_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libidn2.Proof.Inferred.LibLookup

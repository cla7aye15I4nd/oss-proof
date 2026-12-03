import Krb5.Code.src.lib.krb5.os.«toffset.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/os/toffset.c`: bodies proved under an inferred footprint

`krb5_get_time_offsets`, `krb5_set_debugging_time`, `krb5_set_time_offsets`,
`krb5_use_natural_time`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5OsToffset

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_get_time_offsets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_time_offsets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_get_time_offsets.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_get_time_offsets.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_get_time_offsets.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem krb5_get_time_offsets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "os_context" = some (16, (.structTy "_krb5_os_context")))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "time_offset" = some (4, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "usec_offset" = some (8, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_get_time_offsets" Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_get_time_offsets (krb5_get_time_offsets_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_set_debugging_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_set_debugging_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_debugging_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_debugging_time.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToRW tags g.1 (g.2.1 + 28) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_debugging_time.retTy rv⌝

theorem krb5_set_debugging_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "os_context" = some (16, (.structTy "_krb5_os_context")))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "time_offset" = some (4, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "usec_offset" = some (8, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "os_flags" = some (12, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_set_debugging_time" Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_debugging_time (krb5_set_debugging_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_set_time_offsets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_set_time_offsets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_time_offsets.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_time_offsets.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToRW tags g.1 (g.2.1 + 28) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_time_offsets.retTy rv⌝

theorem krb5_set_time_offsets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "os_context" = some (16, (.structTy "_krb5_os_context")))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "time_offset" = some (4, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "usec_offset" = some (8, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "os_flags" = some (12, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_set_time_offsets" Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_set_time_offsets (krb5_set_time_offsets_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_use_natural_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_use_natural_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_use_natural_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_use_natural_time.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 28) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_use_natural_time.retTy rv⌝

theorem krb5_use_natural_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "os_context" = some (16, (.structTy "_krb5_os_context")))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "os_flags" = some (12, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "krb5_use_natural_time" Krb5.LibKrb5Os.Toffset.sourceTU_fn_krb5_use_natural_time (krb5_use_natural_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5OsToffset

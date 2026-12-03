import Krb5.Code.src.lib.gssapi.krb5.«disp_status.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/krb5/disp_status.c`: bodies proved under an inferred footprint

`compare_OM_uint32`, `gsserrmap__copy_key`, `gsserrmap_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibGssapiKrb5DispStatus

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `compare_OM_uint32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def compare_OM_uint32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_compare_OM_uint32.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_compare_OM_uint32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_compare_OM_uint32.retTy rv⌝

theorem compare_OM_uint32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "compare_OM_uint32" Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_compare_OM_uint32 (compare_OM_uint32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gsserrmap__copy_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gsserrmap__copy_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap__copy_key.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap__copy_key.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap__copy_key.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))

theorem gsserrmap__copy_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "gsserrmap__copy_key" Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap__copy_key (gsserrmap__copy_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gsserrmap_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gsserrmap_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap_init.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "gsserrmap__element"))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.structTy "gsserrmap__element"))

theorem gsserrmap_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "gsserrmap__head") "first" = some (0, (.ptr (.structTy "gsserrmap__element")))) :
    PCMBodyValid prog cfg ext n "gsserrmap_init" Krb5.LibGssapiKrb5.DispStatus.sourceTU_fn_gsserrmap_init (gsserrmap_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibGssapiKrb5DispStatus

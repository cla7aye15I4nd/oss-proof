import Krb5.Code.src.lib.krb5.rcache.«rc_base.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/rcache/rc_base.c`: bodies proved under an inferred footprint

`k5_rc_get_name`, `krb5_rc_default`, `krb5_rc_destroy`, `krb5_rc_get_lifespan`,
`krb5_rc_initialize`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5RcacheRcBase

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_rc_get_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_rc_get_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_k5_rc_get_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_k5_rc_get_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_k5_rc_get_name.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2

theorem k5_rc_get_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_rc_st") "name" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "k5_rc_get_name" Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_k5_rc_get_name (k5_rc_get_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_rc_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_rc_default_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_default.params.map (·.ty)
  retTy := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_default.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_default.retTy rv⌝

theorem krb5_rc_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_rc_default" Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_default (krb5_rc_default_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_rc_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_rc_destroy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_destroy.params.map (·.ty)
  retTy := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_destroy.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_destroy.retTy rv⌝

theorem krb5_rc_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_rc_destroy" Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_destroy (krb5_rc_destroy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_rc_get_lifespan`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_rc_get_lifespan_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_get_lifespan.params.map (·.ty)
  retTy := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_get_lifespan.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_get_lifespan.retTy rv⌝

theorem krb5_rc_get_lifespan_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_rc_get_lifespan" Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_get_lifespan (krb5_rc_get_lifespan_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `krb5_rc_initialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_rc_initialize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_initialize.params.map (·.ty)
  retTy := Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_initialize.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_initialize.retTy rv⌝

theorem krb5_rc_initialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_rc_initialize" Krb5.LibKrb5Rcache.RcBase.sourceTU_fn_krb5_rc_initialize (krb5_rc_initialize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5RcacheRcBase

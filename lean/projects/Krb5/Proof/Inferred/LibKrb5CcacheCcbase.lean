import Krb5.Code.src.lib.krb5.ccache.«ccbase.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/ccbase.c`: bodies proved under an inferred footprint

`k5_cc_mutex_assert_locked`, `k5_cc_mutex_assert_unlocked`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5CcacheCcbase

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cc_mutex_assert_locked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cc_mutex_assert_locked_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_locked.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_locked.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_locked.retTy rv⌝

theorem k5_cc_mutex_assert_locked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_assert_locked" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_locked (k5_cc_mutex_assert_locked_inferred_spec prog.tags) := by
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

/-- `k5_cc_mutex_assert_unlocked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cc_mutex_assert_unlocked_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_unlocked.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_unlocked.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_unlocked.retTy rv⌝

theorem k5_cc_mutex_assert_unlocked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_assert_unlocked" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_assert_unlocked (k5_cc_mutex_assert_unlocked_inferred_spec prog.tags) := by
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

end Krb5.Proof.Inferred.LibKrb5CcacheCcbase

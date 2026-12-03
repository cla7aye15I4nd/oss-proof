import Krb5.Code.src.lib.krb5.krb.«conv_creds.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/conv_creds.c`: bodies proved under an inferred footprint

`krb524_convert_creds_kdc`, `krb524_init_ets`, `krb5_524_convert_creds`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbConvCreds

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb524_convert_creds_kdc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb524_convert_creds_kdc_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_convert_creds_kdc.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_convert_creds_kdc.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_convert_creds_kdc.retTy rv⌝

theorem krb524_convert_creds_kdc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb524_convert_creds_kdc" Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_convert_creds_kdc (krb524_convert_creds_kdc_inferred_spec prog.tags) := by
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

/-- `krb524_init_ets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb524_init_ets_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_init_ets.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_init_ets.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_init_ets.retTy rv⌝

theorem krb524_init_ets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb524_init_ets" Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb524_init_ets (krb524_init_ets_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_524_convert_creds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_524_convert_creds_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb5_524_convert_creds.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb5_524_convert_creds.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb5_524_convert_creds.retTy rv⌝

theorem krb5_524_convert_creds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "krb5_524_convert_creds" Krb5.LibKrb5Krb.ConvCreds.sourceTU_fn_krb5_524_convert_creds (krb5_524_convert_creds_inferred_spec prog.tags) := by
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

end Krb5.Proof.Inferred.LibKrb5KrbConvCreds

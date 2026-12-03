import Krb5.Code.src.lib.krb5.krb.«bld_princ.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/bld_princ.c`: bodies proved under an inferred footprint

`krb5_anonymous_principal`, `krb5_anonymous_realm`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbBldPrinc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_anonymous_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_anonymous_principal_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_principal.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_principal.retTy rv⌝

theorem krb5_anonymous_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "krb5_anonymous_principal" ++ prog.globalEnv).lookup "anon_princ" = some (b0, (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) :
    PCMBodyValid prog cfg ext n "krb5_anonymous_principal" Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_principal (krb5_anonymous_principal_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_anonymous_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_anonymous_realm_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_realm.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_realm.retTy rv⌝

theorem krb5_anonymous_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "krb5_anonymous_realm" ++ prog.globalEnv).lookup "anon_realm_data" = some (b0, (.const_ (.typedef "krb5_data" (.structTy "_krb5_data"))))) :
    PCMBodyValid prog cfg ext n "krb5_anonymous_realm" Krb5.LibKrb5Krb.BldPrinc.sourceTU_fn_krb5_anonymous_realm (krb5_anonymous_realm_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbBldPrinc

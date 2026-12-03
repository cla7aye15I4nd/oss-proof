import OpenLDAP.Code.libraries.libldap.«url.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/libldap/url.c`: bodies proved under an inferred footprint

`ldap_int_unhex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LibldapUrl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_int_unhex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_int_unhex_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_int_unhex.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_int_unhex.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g] ∧ (¬(BitVec.toInt g).bmod 4294967296 ≥ 48 →  ¬(BitVec.toInt g).bmod 4294967296 ≥ 65 →   -2147483648 ≤ (BitVec.toInt g).bmod 4294967296 - 97 ∧ (BitVec.toInt g).bmod 4294967296 - 97 ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Url.sourceTU_fn_ldap_int_unhex.retTy rv⌝

theorem ldap_int_unhex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ldap_int_unhex" OpenLDAP.Libldap.Url.sourceTU_fn_ldap_int_unhex (ldap_int_unhex_inferred_spec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end OpenLDAP.Proof.Inferred.LibldapUrl

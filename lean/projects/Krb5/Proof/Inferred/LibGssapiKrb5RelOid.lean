import Krb5.Code.src.lib.gssapi.krb5.«rel_oid.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/krb5/rel_oid.c`: bodies proved under an inferred footprint

`krb5_gss_internal_release_oid`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibGssapiKrb5RelOid

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_internal_release_oid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_gss_internal_release_oid_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) (b5 : BlockId) (b6 : BlockId) (b7 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.RelOid.sourceTU_fn_krb5_gss_internal_release_oid.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.RelOid.sourceTU_fn_krb5_gss_internal_release_oid.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.1 ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b5 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b6 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b7 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.RelOid.sourceTU_fn_krb5_gss_internal_release_oid.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags b3 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b5 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b6 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b7 0 g.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) g.2.2.2.2.2.2.2.2.2.2.2

theorem krb5_gss_internal_release_oid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId}
    (hgv2 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_mech_krb5" = some (b2, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv3 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_mech_krb5_old" = some (b3, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv4 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_mech_krb5_wrong" = some (b4, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv5 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_mech_iakerb" = some (b5, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv6 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_nt_krb5_name" = some (b6, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv7 : (prog.fnStatics "krb5_gss_internal_release_oid" ++ prog.globalEnv).lookup "gss_nt_krb5_principal" = some (b7, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))) :
    PCMBodyValid prog cfg ext n "krb5_gss_internal_release_oid" Krb5.LibGssapiKrb5.RelOid.sourceTU_fn_krb5_gss_internal_release_oid (krb5_gss_internal_release_oid_inferred_spec prog.tags b2 b3 b4 b5 b6 b7) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v3, v4, v5, v6, v7⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibGssapiKrb5RelOid

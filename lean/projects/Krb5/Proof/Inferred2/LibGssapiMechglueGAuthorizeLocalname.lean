import Krb5.Code.src.lib.gssapi.mechglue.«g_authorize_localname.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/mechglue/g_authorize_localname.c`: bodies that call functions

`gss_authorize_localname`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibGssapiMechglueGAuthorizeLocalname

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_authorize_localname`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mech_authorize_localname`, `attr_authorize_localname`, `compare_names_authorize_localname`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_authorize_localname_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GAuthorizeLocalname.sourceTU_fn_gss_authorize_localname.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GAuthorizeLocalname.sourceTU_fn_gss_authorize_localname.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GAuthorizeLocalname.sourceTU_fn_gss_authorize_localname.retTy rv⌝

theorem gss_authorize_localname_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_authorize_localname" ++ prog.globalEnv).lookup "mech_authorize_localname" = none)
    (hce0 : enumConst? prog.tags "mech_authorize_localname" = none)
    (hcp0 : prog.fnProtos "mech_authorize_localname" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mech_authorize_localname" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "gss_authorize_localname" ++ prog.globalEnv).lookup "attr_authorize_localname" = none)
    (hce1 : enumConst? prog.tags "attr_authorize_localname" = none)
    (hcp1 : prog.fnProtos "attr_authorize_localname" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "attr_authorize_localname" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hcl2 : (prog.fnStatics "gss_authorize_localname" ++ prog.globalEnv).lookup "compare_names_authorize_localname" = none)
    (hce2 : enumConst? prog.tags "compare_names_authorize_localname" = none)
    (hcp2 : prog.fnProtos "compare_names_authorize_localname" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "compare_names_authorize_localname" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_union_name_t" (.ptr (.structTy "gss_name_struct")))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_name_struct") "mech_type" = some (24, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))) :
    PCMBodyValid prog cfg ext n "gss_authorize_localname" Krb5.LibGssapiMechglue.GAuthorizeLocalname.sourceTU_fn_gss_authorize_localname (gss_authorize_localname_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v1, gc0, gc1, gc2⟩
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

end Krb5.Proof.Inferred2.LibGssapiMechglueGAuthorizeLocalname

import Krb5.Code.src.lib.gssapi.generic.«oid_ops.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/generic/oid_ops.c`: bodies that call functions

`generic_gss_release_oid`.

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

namespace Krb5.Proof.Inferred2.LibGssapiGenericOidOps

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `generic_gss_release_oid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def generic_gss_release_oid_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) (b5 : BlockId) (b6 : BlockId) (b7 : BlockId) (b8 : BlockId) (b9 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.OidOps.sourceTU_fn_generic_gss_release_oid.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.OidOps.sourceTU_fn_generic_gss_release_oid.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val × Val × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags b2 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b3 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b5 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b6 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b7 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b8 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b9 0 g.2.2.2.2.2.2.1 (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.OidOps.sourceTU_fn_generic_gss_release_oid.retTy rv⌝

theorem generic_gss_release_oid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId} {b8 : BlockId} {b9 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void)))
    (hgv2 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_USER_NAME" = some (b2, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv3 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_MACHINE_UID_NAME" = some (b3, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv4 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_STRING_UID_NAME" = some (b4, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv5 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_HOSTBASED_SERVICE" = some (b5, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv6 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_ANONYMOUS" = some (b6, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv7 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_EXPORT_NAME" = some (b7, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv8 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "GSS_C_NT_COMPOSITE_EXPORT" = some (b8, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))
    (hgv9 : (prog.fnStatics "generic_gss_release_oid" ++ prog.globalEnv).lookup "gss_nt_service_name" = some (b9, (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))) :
    PCMBodyValid prog cfg ext n "generic_gss_release_oid" Krb5.LibGssapiGeneric.OidOps.sourceTU_fn_generic_gss_release_oid (generic_gss_release_oid_inferred_spec prog.tags b2 b3 b4 b5 b6 b7 b8 b9 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b10, o10, q, v2, v3, v4, v5, v6, v7, v8, v9, v10, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiGenericOidOps

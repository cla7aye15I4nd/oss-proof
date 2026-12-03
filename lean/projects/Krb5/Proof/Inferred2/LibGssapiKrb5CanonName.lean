import Krb5.Code.src.lib.gssapi.krb5.«canon_name.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/canon_name.c`: bodies that call functions

`krb5_gss_canonicalize_name`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5CanonName

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_canonicalize_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`, `krb5_gss_duplicate_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_canonicalize_name_inferred_spec (tags : TypeEnv) (b4 : BlockId) (b6 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.CanonName.sourceTU_fn_krb5_gss_canonicalize_name.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.CanonName.sourceTU_fn_krb5_gss_canonicalize_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 32 × Val × BitVec 32 × Val × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b6 0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.CanonName.sourceTU_fn_krb5_gss_canonicalize_name.retTy rv⌝

theorem krb5_gss_canonicalize_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {b6 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_canonicalize_name" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "krb5_gss_canonicalize_name" ++ prog.globalEnv).lookup "krb5_gss_duplicate_name" = none)
    (hce1 : enumConst? prog.tags "krb5_gss_duplicate_name" = none)
    (hcp1 : prog.fnProtos "krb5_gss_duplicate_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_gss_duplicate_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void)))
    (hgv4 : (prog.fnStatics "krb5_gss_canonicalize_name" ++ prog.globalEnv).lookup "gss_mech_krb5" = some (b4, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))))
    (hgv6 : (prog.fnStatics "krb5_gss_canonicalize_name" ++ prog.globalEnv).lookup "gss_mech_krb5_old" = some (b6, (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))))) :
    PCMBodyValid prog cfg ext n "krb5_gss_canonicalize_name" Krb5.LibGssapiKrb5.CanonName.sourceTU_fn_krb5_gss_canonicalize_name (krb5_gss_canonicalize_name_inferred_spec prog.tags b4 b6 P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b5, o5, b7, o7, q, v2, v7, v1, v8, v4, v6, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5CanonName

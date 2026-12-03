import Krb5.Code.src.lib.gssapi.mechglue.«g_oid_ops.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/mechglue/g_oid_ops.c`: bodies that call functions

`gss_add_oid_set_member`, `gss_create_empty_oid_set`, `gss_oid_equal`, `gss_oid_to_str`,
`gss_str_to_oid`, `gss_test_oid_set_member`.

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

namespace Krb5.Proof.Inferred2.LibGssapiMechglueGOidOps

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_add_oid_set_member`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `generic_gss_add_oid_set_member`, `gssint_mecherrmap_map_errcode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_add_oid_set_member_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_add_oid_set_member.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_add_oid_set_member.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_add_oid_set_member.retTy rv⌝

theorem gss_add_oid_set_member_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_add_oid_set_member" ++ prog.globalEnv).lookup "generic_gss_add_oid_set_member" = none)
    (hce0 : enumConst? prog.tags "generic_gss_add_oid_set_member" = none)
    (hcp0 : prog.fnProtos "generic_gss_add_oid_set_member" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_add_oid_set_member" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "gss_add_oid_set_member" ++ prog.globalEnv).lookup "gssint_mecherrmap_map_errcode" = none)
    (hce1 : enumConst? prog.tags "gssint_mecherrmap_map_errcode" = none)
    (hcp1 : prog.fnProtos "gssint_mecherrmap_map_errcode" = some ((PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_map_errcode" (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gss_add_oid_set_member" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_add_oid_set_member (gss_add_oid_set_member_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, v2, gc0, gc1⟩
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

/-- `gss_create_empty_oid_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `generic_gss_create_empty_oid_set`, `gssint_mecherrmap_map_errcode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_create_empty_oid_set_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_create_empty_oid_set.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_create_empty_oid_set.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_create_empty_oid_set.retTy rv⌝

theorem gss_create_empty_oid_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_create_empty_oid_set" ++ prog.globalEnv).lookup "generic_gss_create_empty_oid_set" = none)
    (hce0 : enumConst? prog.tags "generic_gss_create_empty_oid_set" = none)
    (hcp0 : prog.fnProtos "generic_gss_create_empty_oid_set" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_create_empty_oid_set" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "gss_create_empty_oid_set" ++ prog.globalEnv).lookup "gssint_mecherrmap_map_errcode" = none)
    (hce1 : enumConst? prog.tags "gssint_mecherrmap_map_errcode" = none)
    (hcp1 : prog.fnProtos "gssint_mecherrmap_map_errcode" = some ((PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_map_errcode" (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1)) :
    PCMBodyValid prog cfg ext n "gss_create_empty_oid_set" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_create_empty_oid_set (gss_create_empty_oid_set_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `gss_oid_equal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_oid_equal_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_equal.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_equal.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_equal.retTy rv⌝

theorem gss_oid_equal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_oid_equal" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gss_oid_equal" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_equal (gss_oid_equal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3, gc0⟩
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

/-- `gss_oid_to_str`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `generic_gss_oid_to_str`, `gssint_mecherrmap_map_errcode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_oid_to_str_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_to_str.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_to_str.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.ptr .void) ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_to_str.retTy rv⌝

theorem gss_oid_to_str_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_oid_to_str" ++ prog.globalEnv).lookup "generic_gss_oid_to_str" = none)
    (hce0 : enumConst? prog.tags "generic_gss_oid_to_str" = none)
    (hcp0 : prog.fnProtos "generic_gss_oid_to_str" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_oid_to_str" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "gss_oid_to_str" ++ prog.globalEnv).lookup "gssint_mecherrmap_map_errcode" = none)
    (hce1 : enumConst? prog.tags "gssint_mecherrmap_map_errcode" = none)
    (hcp1 : prog.fnProtos "gssint_mecherrmap_map_errcode" = some ((PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_map_errcode" (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void)))
    (hfl2 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gss_oid_to_str" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_oid_to_str (gss_oid_to_str_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v4, gc0, gc1⟩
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

/-- `gss_str_to_oid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `generic_gss_str_to_oid`, `gssint_mecherrmap_map_errcode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_str_to_oid_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_str_to_oid.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_str_to_oid.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))) ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_str_to_oid.retTy rv⌝

theorem gss_str_to_oid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_str_to_oid" ++ prog.globalEnv).lookup "generic_gss_str_to_oid" = none)
    (hce0 : enumConst? prog.tags "generic_gss_str_to_oid" = none)
    (hcp0 : prog.fnProtos "generic_gss_str_to_oid" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_str_to_oid" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "gss_str_to_oid" ++ prog.globalEnv).lookup "gssint_mecherrmap_map_errcode" = none)
    (hce1 : enumConst? prog.tags "gssint_mecherrmap_map_errcode" = none)
    (hcp1 : prog.fnProtos "gssint_mecherrmap_map_errcode" = some ((PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_map_errcode" (PCMFnSpec.handed [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "gss_str_to_oid" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_str_to_oid (gss_str_to_oid_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v2, gc0, gc1⟩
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

/-- `gss_test_oid_set_member`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `generic_gss_test_oid_set_member`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gss_test_oid_set_member_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_test_oid_set_member.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_test_oid_set_member.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.int .i32) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_test_oid_set_member.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.int .i32)

theorem gss_test_oid_set_member_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_test_oid_set_member" ++ prog.globalEnv).lookup "generic_gss_test_oid_set_member" = none)
    (hce0 : enumConst? prog.tags "generic_gss_test_oid_set_member" = none)
    (hcp0 : prog.fnProtos "generic_gss_test_oid_set_member" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_test_oid_set_member" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "gss_test_oid_set_member" Krb5.LibGssapiMechglue.GOidOps.sourceTU_fn_gss_test_oid_set_member (gss_test_oid_set_member_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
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

end Krb5.Proof.Inferred2.LibGssapiMechglueGOidOps

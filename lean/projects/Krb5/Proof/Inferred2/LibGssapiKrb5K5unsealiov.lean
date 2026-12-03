import Krb5.Code.src.lib.gssapi.krb5.«k5unsealiov.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/k5unsealiov.c`: bodies that call functions

`kg_unseal_iov`, `krb5_gss_unwrap_iov`, `krb5_gss_verify_mic_iov`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5K5unsealiov

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_unseal_iov`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kg_locate_iov`, `kg_unseal_iov_token`, `kg_unseal_stream_iov`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_unseal_iov_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_kg_unseal_iov.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_kg_unseal_iov.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 8 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 10).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 10).toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_kg_unseal_iov.retTy rv⌝

theorem kg_unseal_iov_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_unseal_iov" ++ prog.globalEnv).lookup "kg_locate_iov" = none)
    (hce0 : enumConst? prog.tags "kg_locate_iov" = none)
    (hcp0 : prog.fnProtos "kg_locate_iov" = some ((PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kg_locate_iov" (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0))
    (hcl1 : (prog.fnStatics "kg_unseal_iov" ++ prog.globalEnv).lookup "kg_unseal_iov_token" = none)
    (hce1 : enumConst? prog.tags "kg_unseal_iov_token" = none)
    (hcp1 : prog.fnProtos "kg_unseal_iov_token" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kg_unseal_iov_token" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hcl2 : (prog.fnStatics "kg_unseal_iov" ++ prog.globalEnv).lookup "kg_unseal_stream_iov" = none)
    (hce2 : enumConst? prog.tags "kg_unseal_stream_iov" = none)
    (hcp2 : prog.fnProtos "kg_unseal_stream_iov" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "kg_unseal_stream_iov" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "krb5_gss_ctx_id_rec" (.structTy "_krb5_gss_ctx_id_rec"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "terminated" = some (4, (.bitField (.int .u32) 1 4)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "established" = some (4, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "kg_unseal_iov" Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_kg_unseal_iov (kg_unseal_iov_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, _x6, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_unwrap_iov`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kg_unseal_iov`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_unwrap_iov_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_unwrap_iov.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_unwrap_iov.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 513)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_unwrap_iov.retTy rv⌝

theorem krb5_gss_unwrap_iov_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_unwrap_iov" ++ prog.globalEnv).lookup "kg_unseal_iov" = none)
    (hce0 : enumConst? prog.tags "kg_unseal_iov" = none)
    (hcp0 : prog.fnProtos "kg_unseal_iov" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kg_unseal_iov" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_gss_unwrap_iov" Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_unwrap_iov (krb5_gss_unwrap_iov_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_verify_mic_iov`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kg_unseal_iov`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_verify_mic_iov_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_verify_mic_iov.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_verify_mic_iov.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 257)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_verify_mic_iov.retTy rv⌝

theorem krb5_gss_verify_mic_iov_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_verify_mic_iov" ++ prog.globalEnv).lookup "kg_unseal_iov" = none)
    (hce0 : enumConst? prog.tags "kg_unseal_iov" = none)
    (hcp0 : prog.fnProtos "kg_unseal_iov" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kg_unseal_iov" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_qop_t" (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32)] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_gss_verify_mic_iov" Krb5.LibGssapiKrb5.K5unsealiov.sourceTU_fn_krb5_gss_verify_mic_iov (krb5_gss_verify_mic_iov_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5K5unsealiov

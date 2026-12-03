import Krb5.Code.src.lib.gssapi.krb5.«ser_sctx.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/ser_sctx.c`: bodies that call functions

`kg_oid_externalize`, `kg_seqstate_externalize`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5SerSctx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_oid_externalize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_ser_pack_int32`, `krb5_ser_pack_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_oid_externalize_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_oid_externalize.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_oid_externalize.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × G0 × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [ofIntCast IntKind.i32   (if (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).signed = true then    (BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits      (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647369).toInt       else (↑(BitVec.ofInt IntKind.i64.bits 1760647369).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits        (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647369).toInt         else (↑(BitVec.ofInt IntKind.i64.bits 1760647369).toNat : Int))).toNat :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.1.toNat : Int))),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.1.toNat : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [ofIntCast IntKind.i32   (if (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).signed = true then    (BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits      (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647369).toInt       else (↑(BitVec.ofInt IntKind.i64.bits 1760647369).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits        (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647369).toInt         else (↑(BitVec.ofInt IntKind.i64.bits 1760647369).toNat : Int))).toNat :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_oid_externalize.retTy rv⌝

theorem kg_oid_externalize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_oid_externalize" ++ prog.globalEnv).lookup "krb5_ser_pack_int32" = none)
    (hce0 : enumConst? prog.tags "krb5_ser_pack_int32" = none)
    (hcp0 : prog.fnProtos "krb5_ser_pack_int32" = some ((PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_ser_pack_int32" (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "kg_oid_externalize" ++ prog.globalEnv).lookup "krb5_ser_pack_bytes" = none)
    (hce1 : enumConst? prog.tags "krb5_ser_pack_bytes" = none)
    (hcp1 : prog.fnProtos "krb5_ser_pack_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_ser_pack_bytes" (PCMFnSpec.handed [(.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "length" = some (0, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_OID_desc_struct") "elements" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "kg_oid_externalize" Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_oid_externalize (kg_oid_externalize_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0, gc1, gc2, gc3⟩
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

/-- `kg_seqstate_externalize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_ser_pack_int32`, `gssint_g_seqstate_externalize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_seqstate_externalize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_seqstate_externalize.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_seqstate_externalize.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [ofIntCast IntKind.i32   (if (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).signed = true then    (BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits      (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647368).toInt       else (↑(BitVec.ofInt IntKind.i64.bits 1760647368).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits        (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647368).toInt         else (↑(BitVec.ofInt IntKind.i64.bits 1760647368).toNat : Int))).toNat :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2 [ofIntCast IntKind.i32   (if (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).signed = true then    (BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits      (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647368).toInt       else (↑(BitVec.ofInt IntKind.i64.bits 1760647368).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i64.rank < 3 then IntKind.i32 else IntKind.i64).bits        (-if true = true then (BitVec.ofInt IntKind.i64.bits 1760647368).toInt         else (↑(BitVec.ofInt IntKind.i64.bits 1760647368).toNat : Int))).toNat :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_seqstate_externalize.retTy rv⌝

theorem kg_seqstate_externalize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_seqstate_externalize" ++ prog.globalEnv).lookup "krb5_ser_pack_int32" = none)
    (hce0 : enumConst? prog.tags "krb5_ser_pack_int32" = none)
    (hcp0 : prog.fnProtos "krb5_ser_pack_int32" = some ((PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_ser_pack_int32" (PCMFnSpec.handed [(.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "kg_seqstate_externalize" ++ prog.globalEnv).lookup "gssint_g_seqstate_externalize" = none)
    (hce1 : enumConst? prog.tags "gssint_g_seqstate_externalize" = none)
    (hcp1 : prog.fnProtos "gssint_g_seqstate_externalize" = some ((PCMFnSpec.handed [(.typedef "g_seqnum_state" (.ptr (.structTy "g_seqnum_state_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i64) P1).retTy, (PCMFnSpec.handed [(.typedef "g_seqnum_state" (.ptr (.structTy "g_seqnum_state_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i64) P1).paramTys, (PCMFnSpec.handed [(.typedef "g_seqnum_state" (.ptr (.structTy "g_seqnum_state_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i64) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssint_g_seqstate_externalize" (PCMFnSpec.handed [(.typedef "g_seqnum_state" (.ptr (.structTy "g_seqnum_state_st"))), (.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i64) P1)) :
    PCMBodyValid prog cfg ext n "kg_seqstate_externalize" Krb5.LibGssapiKrb5.SerSctx.sourceTU_fn_kg_seqstate_externalize (kg_seqstate_externalize_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0, gc1, gc2⟩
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

end Krb5.Proof.Inferred2.LibGssapiKrb5SerSctx

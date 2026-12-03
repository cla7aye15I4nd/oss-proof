import Krb5.Code.src.lib.gssapi.krb5.«util_crypt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/util_crypt.c`: bodies that call functions

`kg_copy_keys`, `kg_locate_header_iov`, `kg_translate_iov`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5UtilCrypt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_copy_keys`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_k_free_key`, `krb5_k_create_key`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_copy_keys_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_copy_keys.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_copy_keys.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Val × Val × G0 × G1 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 80) (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))) g.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 88) (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 0) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 80) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 0) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 88) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_copy_keys.retTy rv⌝

theorem kg_copy_keys_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_copy_keys" ++ prog.globalEnv).lookup "krb5_k_free_key" = none)
    (hce0 : enumConst? prog.tags "krb5_k_free_key" = none)
    (hcp0 : prog.fnProtos "krb5_k_free_key" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_k_free_key" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))] false .void P0))
    (hcl1 : (prog.fnStatics "kg_copy_keys" ++ prog.globalEnv).lookup "krb5_k_create_key" = none)
    (hce1 : enumConst? prog.tags "krb5_k_create_key" = none)
    (hcp1 : prog.fnProtos "krb5_k_create_key" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_k_create_key" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "enc" = some (80, (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5_key_st") "keyblock" = some (0, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_gss_ctx_id_rec") "seq" = some (88, (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))))) :
    PCMBodyValid prog cfg ext n "kg_copy_keys" Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_copy_keys (kg_copy_keys_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, v0, v1, gc0, gc1, gc2, gc3⟩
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

/-- `kg_locate_header_iov`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kg_locate_iov`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_locate_header_iov_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_locate_header_iov.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_locate_header_iov.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 12).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 12).toNat : Int))] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_locate_header_iov.retTy rv⌝

theorem kg_locate_header_iov_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_locate_header_iov" ++ prog.globalEnv).lookup "kg_locate_iov" = none)
    (hce0 : enumConst? prog.tags "kg_locate_iov" = none)
    (hcp0 : prog.fnProtos "kg_locate_iov" = some ((PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kg_locate_iov" (PCMFnSpec.handed [(.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "gss_iov_buffer_t" (.ptr (.structTy "gss_iov_buffer_desc_struct"))) P0)) :
    PCMBodyValid prog cfg ext n "kg_locate_header_iov" Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_locate_header_iov (kg_locate_header_iov_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_translate_iov`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kg_translate_iov_v3`, `kg_translate_iov_v1`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_translate_iov_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_translate_iov.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_translate_iov.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_translate_iov.retTy rv⌝

theorem kg_translate_iov_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_translate_iov" ++ prog.globalEnv).lookup "kg_translate_iov_v3" = none)
    (hce0 : enumConst? prog.tags "kg_translate_iov_v3" = none)
    (hcp0 : prog.fnProtos "kg_translate_iov_v3" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kg_translate_iov_v3" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.int .i32), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "kg_translate_iov" ++ prog.globalEnv).lookup "kg_translate_iov_v1" = none)
    (hce1 : enumConst? prog.tags "kg_translate_iov_v1" = none)
    (hcp1 : prog.fnProtos "kg_translate_iov_v1" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kg_translate_iov_v1" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.ptr (.ptr (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1)) :
    PCMBodyValid prog cfg ext n "kg_translate_iov" Krb5.LibGssapiKrb5.UtilCrypt.sourceTU_fn_kg_translate_iov (kg_translate_iov_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4, _x5, b6, o6, _x7, b8, o8, b9, o9, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 _
  subst _ha0
  subst _ha6
  subst _ha8
  subst _ha9
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5UtilCrypt

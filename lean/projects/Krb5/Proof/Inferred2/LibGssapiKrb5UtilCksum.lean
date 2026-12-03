import Krb5.Code.src.lib.gssapi.krb5.«util_cksum.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/util_cksum.c`: bodies that call functions

`kg_make_checksum_iov_v3`, `kg_verify_checksum_iov_v3`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5UtilCksum

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_make_checksum_iov_v3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `checksum_iov_v3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_make_checksum_iov_v3_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_make_checksum_iov_v3.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_make_checksum_iov_v3.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_make_checksum_iov_v3.retTy rv⌝

theorem kg_make_checksum_iov_v3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_make_checksum_iov_v3" ++ prog.globalEnv).lookup "checksum_iov_v3" = none)
    (hce0 : enumConst? prog.tags "checksum_iov_v3" = none)
    (hcp0 : prog.fnProtos "checksum_iov_v3" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "checksum_iov_v3" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "kg_make_checksum_iov_v3" Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_make_checksum_iov_v3 (kg_make_checksum_iov_v3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha3
  subst _ha5
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_verify_checksum_iov_v3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `checksum_iov_v3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kg_verify_checksum_iov_v3_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_verify_checksum_iov_v3.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_verify_checksum_iov_v3.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.u64 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_verify_checksum_iov_v3.retTy rv⌝

theorem kg_verify_checksum_iov_v3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_verify_checksum_iov_v3" ++ prog.globalEnv).lookup "checksum_iov_v3" = none)
    (hce0 : enumConst? prog.tags "checksum_iov_v3" = none)
    (hcp0 : prog.fnProtos "checksum_iov_v3" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "checksum_iov_v3" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_cksumtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "size_t" (.int .u64)), (.typedef "krb5_key" (.ptr (.structTy "krb5_key_st"))), (.typedef "krb5_keyusage" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "gss_iov_buffer_desc" (.structTy "gss_iov_buffer_desc_struct"))), (.int .i32), (.int .i32), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_boolean" (.int .u32)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "kg_verify_checksum_iov_v3" Krb5.LibGssapiKrb5.UtilCksum.sourceTU_fn_kg_verify_checksum_iov_v3 (kg_verify_checksum_iov_v3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, _x4, b5, o5, _x6, _x7, b8, o8, gc0⟩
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
  injection heq with _ha8 _
  subst _ha0
  subst _ha3
  subst _ha5
  subst _ha8
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiKrb5UtilCksum

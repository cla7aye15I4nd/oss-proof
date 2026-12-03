import Krb5.Code.src.lib.krb5.«asn.1».«asn1_encode.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/asn.1/asn1_encode.c`: bodies that call functions

`k5_asn1_decode_atype`, `k5_asn1_encode_atype`, `k5_asn1_encode_bitstring`,
`k5_asn1_encode_bool`, `k5_asn1_encode_bytestring`.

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

namespace Krb5.Proof.Inferred2.LibKrb5Asn1Asn1Encode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_asn1_decode_atype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `decode_atype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_asn1_decode_atype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_decode_atype.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_decode_atype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_decode_atype.retTy rv⌝

theorem k5_asn1_decode_atype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_asn1_decode_atype" ++ prog.globalEnv).lookup "decode_atype" = none)
    (hce0 : enumConst? prog.tags "decode_atype" = none)
    (hcp0 : prog.fnProtos "decode_atype" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr .void)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr .void)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr .void)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "decode_atype" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr .void)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "k5_asn1_decode_atype" Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_decode_atype (k5_asn1_decode_atype_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_asn1_encode_atype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `encode_atype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_asn1_encode_atype_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_atype.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_atype.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_atype.retTy rv⌝

theorem k5_asn1_encode_atype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_asn1_encode_atype" ++ prog.globalEnv).lookup "encode_atype" = none)
    (hce0 : enumConst? prog.tags "encode_atype" = none)
    (hcp0 : prog.fnProtos "encode_atype" = some ((PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "encode_atype" (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.typedef "taginfo" (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))])))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "k5_asn1_encode_atype" Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_atype (k5_asn1_encode_atype_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_asn1_encode_bitstring`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `insert_bytes`, `insert_byte`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_asn1_encode_bitstring_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bitstring.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bitstring.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bitstring.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1

theorem k5_asn1_encode_bitstring_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_asn1_encode_bitstring" ++ prog.globalEnv).lookup "insert_bytes" = none)
    (hce0 : enumConst? prog.tags "insert_bytes" = none)
    (hcp0 : prog.fnProtos "insert_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "insert_bytes" (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_asn1_encode_bitstring" ++ prog.globalEnv).lookup "insert_byte" = none)
    (hce1 : enumConst? prog.tags "insert_byte" = none)
    (hcp1 : prog.fnProtos "insert_byte" = some ((PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "insert_byte" (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P1)) :
    PCMBodyValid prog cfg ext n "k5_asn1_encode_bitstring" Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bitstring (k5_asn1_encode_bitstring_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_asn1_encode_bool`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `insert_byte`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_asn1_encode_bool_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bool.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bool.retTy
  ghost := BlockId × Nat × BitVec 64 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 255).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 255).toNat : Int))] ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bool.retTy rv⌝

theorem k5_asn1_encode_bool_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_asn1_encode_bool" ++ prog.globalEnv).lookup "insert_byte" = none)
    (hce0 : enumConst? prog.tags "insert_byte" = none)
    (hcp0 : prog.fnProtos "insert_byte" = some ((PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "insert_byte" (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))] false .void P0)) :
    PCMBodyValid prog cfg ext n "k5_asn1_encode_bool" Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bool (k5_asn1_encode_bool_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_asn1_encode_bytestring`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `insert_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_asn1_encode_bytestring_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bytestring.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bytestring.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bytestring.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.const_ (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1

theorem k5_asn1_encode_bytestring_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_asn1_encode_bytestring" ++ prog.globalEnv).lookup "insert_bytes" = none)
    (hce0 : enumConst? prog.tags "insert_bytes" = none)
    (hcp0 : prog.fnProtos "insert_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "insert_bytes" (PCMFnSpec.handed [(.ptr (.typedef "asn1buf" (.structTy "asn1buf_st"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "k5_asn1_encode_bytestring" Krb5.LibKrb5Asn1.Asn1Encode.sourceTU_fn_k5_asn1_encode_bytestring (k5_asn1_encode_bytestring_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5Asn1Asn1Encode

import Krb5.Code.src.lib.krb5.krb.«pac.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/pac.c`: bodies that call functions

`krb5_pac_add_buffer`, `krb5_pac_free`, `krb5_pac_verify`, `krb5_pac_verify_ext`,
`mspac_free_internal`, `mspac_request_fini`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbPac

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_pac_add_buffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_pac_add_buffer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_pac_add_buffer_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_add_buffer.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_add_buffer.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_add_buffer.retTy rv⌝

theorem krb5_pac_add_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_pac_add_buffer" ++ prog.globalEnv).lookup "k5_pac_add_buffer" = none)
    (hce0 : enumConst? prog.tags "k5_pac_add_buffer" = none)
    (hcp0 : prog.fnProtos "k5_pac_add_buffer" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_pac_add_buffer" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_pac_add_buffer" Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_add_buffer (krb5_pac_add_buffer_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_pac_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `zapfree`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_pac_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_free.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "k5_pac_buffer")) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "krb5_pac_data")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_free.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "k5_pac_buffer")) g.2.2.2.2.2.2.2.1

theorem krb5_pac_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_pac_free" ++ prog.globalEnv).lookup "zapfree" = none)
    (hce0 : enumConst? prog.tags "zapfree" = none)
    (hcp0 : prog.fnProtos "zapfree" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "zapfree" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_pac_free" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_pac_data") "data" = some (0, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "krb5_pac_data") "buffers" = some (32, (.ptr (.structTy "k5_pac_buffer")))) :
    PCMBodyValid prog cfg ext n "krb5_pac_free" Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_free (krb5_pac_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, v2, gc0, gc1, gc2⟩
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

/-- `krb5_pac_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_pac_verify_ext`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_pac_verify_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify.retTy rv⌝

theorem krb5_pac_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_pac_verify" ++ prog.globalEnv).lookup "krb5_pac_verify_ext" = none)
    (hce0 : enumConst? prog.tags "krb5_pac_verify_ext" = none)
    (hcp0 : prog.fnProtos "krb5_pac_verify_ext" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_pac_verify_ext" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_pac_verify" Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify (krb5_pac_verify_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, b5, o5, gc0⟩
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
  subst _ha3
  subst _ha4
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_pac_verify_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_pac_validate_client`, `verify_pac_checksums`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_pac_verify_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify_ext.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify_ext.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify_ext.retTy rv⌝

theorem krb5_pac_verify_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_pac_verify_ext" ++ prog.globalEnv).lookup "k5_pac_validate_client" = none)
    (hce0 : enumConst? prog.tags "k5_pac_validate_client" = none)
    (hcp0 : prog.fnProtos "k5_pac_validate_client" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_pac_validate_client" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "krb5_pac_verify_ext" ++ prog.globalEnv).lookup "verify_pac_checksums" = none)
    (hce1 : enumConst? prog.tags "verify_pac_checksums" = none)
    (hcp1 : prog.fnProtos "verify_pac_checksums" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "verify_pac_checksums" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.const_ (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1)) :
    PCMBodyValid prog cfg ext n "krb5_pac_verify_ext" Krb5.LibKrb5Krb.Pac.sourceTU_fn_krb5_pac_verify_ext (krb5_pac_verify_ext_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, b5, o5, _x6, gc0, gc1⟩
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
  subst _ha3
  subst _ha4
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mspac_free_internal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_pac_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mspac_free_internal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_free_internal.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_free_internal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_free_internal.retTy rv⌝

theorem mspac_free_internal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mspac_free_internal" ++ prog.globalEnv).lookup "krb5_pac_free" = none)
    (hce0 : enumConst? prog.tags "krb5_pac_free" = none)
    (hcp0 : prog.fnProtos "krb5_pac_free" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_pac_free" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "mspac_free_internal" Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_free_internal (mspac_free_internal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mspac_request_fini`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_pac_free`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def mspac_request_fini_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_request_fini.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_request_fini.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_request_fini.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))) g.2.2.2.2.2.2.2.2.2.1

theorem mspac_request_fini_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mspac_request_fini" ++ prog.globalEnv).lookup "krb5_pac_free" = none)
    (hce0 : enumConst? prog.tags "krb5_pac_free" = none)
    (hcp0 : prog.fnProtos "krb5_pac_free" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_pac_free" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data")))] false .void P0))
    (hcl1 : (prog.fnStatics "mspac_request_fini" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "mspac_context") "pac" = some (0, (.typedef "krb5_pac" (.ptr (.structTy "krb5_pac_data"))))) :
    PCMBodyValid prog cfg ext n "mspac_request_fini" Krb5.LibKrb5Krb.Pac.sourceTU_fn_mspac_request_fini (mspac_request_fini_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0, gc1⟩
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

end Krb5.Proof.Inferred2.LibKrb5KrbPac

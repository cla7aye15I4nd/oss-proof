import Krb5.Code.src.lib.kdb.«kdb_cpw.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kdb/kdb_cpw.c`: bodies that call functions

`krb5_dbe_apw`, `krb5_dbe_ark`, `krb5_dbe_crk`, `krb5_dbe_def_cpw`.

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

namespace Krb5.Proof.Inferred2.LibKdbKdbCpw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_dbe_apw`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rekey`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_dbe_apw_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_apw.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_apw.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_apw.retTy rv⌝

theorem krb5_dbe_apw_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_dbe_apw" ++ prog.globalEnv).lookup "rekey" = none)
    (hce0 : enumConst? prog.tags "rekey" = none)
    (hcp0 : prog.fnProtos "rekey" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rekey" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_dbe_apw" Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_apw (krb5_dbe_apw_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, b5, o5, gc0⟩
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
  subst _ha4
  subst _ha5
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_dbe_ark`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rekey`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_dbe_ark_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_ark.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_ark.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_ark.retTy rv⌝

theorem krb5_dbe_ark_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_dbe_ark" ++ prog.globalEnv).lookup "rekey" = none)
    (hce0 : enumConst? prog.tags "rekey" = none)
    (hcp0 : prog.fnProtos "rekey" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rekey" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_dbe_ark" Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_ark (krb5_dbe_ark_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, gc0⟩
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
  subst _ha4
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_dbe_crk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rekey`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_dbe_crk_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_crk.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_crk.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.int IntKind.u32 g.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_crk.retTy rv⌝

theorem krb5_dbe_crk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_dbe_crk" ++ prog.globalEnv).lookup "rekey" = none)
    (hce0 : enumConst? prog.tags "rekey" = none)
    (hcp0 : prog.fnProtos "rekey" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rekey" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_dbe_crk" Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_crk (krb5_dbe_crk_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, _x4, b5, o5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha5
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_dbe_def_cpw`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `rekey`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_dbe_def_cpw_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_def_cpw.params.map (·.ty)
  retTy := Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_def_cpw.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_def_cpw.retTy rv⌝

theorem krb5_dbe_def_cpw_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_dbe_def_cpw" ++ prog.globalEnv).lookup "rekey" = none)
    (hce0 : enumConst? prog.tags "rekey" = none)
    (hcp0 : prog.fnProtos "rekey" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rekey" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .u32), (.ptr (.typedef "krb5_db_entry" (.structTy "_krb5_db_entry_new")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_dbe_def_cpw" Krb5.LibKdb.KdbCpw.sourceTU_fn_krb5_dbe_def_cpw (krb5_dbe_def_cpw_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, _x6, b7, o7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha7
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

end Krb5.Proof.Inferred2.LibKdbKdbCpw

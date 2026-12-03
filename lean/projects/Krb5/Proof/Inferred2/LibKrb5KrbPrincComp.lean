import Krb5.Code.src.lib.krb5.krb.«princ_comp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/princ_comp.c`: bodies that call functions

`krb5_principal_compare`, `krb5_principal_compare_any_realm`, `krb5_realm_compare`,
`realm_compare_flags`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbPrincComp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_principal_compare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_principal_compare_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_principal_compare_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare.retTy rv⌝

theorem krb5_principal_compare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_principal_compare" ++ prog.globalEnv).lookup "krb5_principal_compare_flags" = none)
    (hce0 : enumConst? prog.tags "krb5_principal_compare_flags" = none)
    (hcp0 : prog.fnProtos "krb5_principal_compare_flags" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_principal_compare_flags" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "krb5_principal_compare" Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare (krb5_principal_compare_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

/-- `krb5_principal_compare_any_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_principal_compare_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_principal_compare_any_realm_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare_any_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare_any_realm.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare_any_realm.retTy rv⌝

theorem krb5_principal_compare_any_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_principal_compare_any_realm" ++ prog.globalEnv).lookup "krb5_principal_compare_flags" = none)
    (hce0 : enumConst? prog.tags "krb5_principal_compare_flags" = none)
    (hcp0 : prog.fnProtos "krb5_principal_compare_flags" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_principal_compare_flags" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "krb5_principal_compare_any_realm" Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_principal_compare_any_realm (krb5_principal_compare_any_realm_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

/-- `krb5_realm_compare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `realm_compare_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_realm_compare_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_realm_compare.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_realm_compare.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_realm_compare.retTy rv⌝

theorem krb5_realm_compare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_realm_compare" ++ prog.globalEnv).lookup "realm_compare_flags" = none)
    (hce0 : enumConst? prog.tags "realm_compare_flags" = none)
    (hcp0 : prog.fnProtos "realm_compare_flags" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "realm_compare_flags" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.int .i32)] false (.typedef "krb5_boolean" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "krb5_realm_compare" Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_krb5_realm_compare (krb5_realm_compare_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

/-- `realm_compare_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `strncasecmp`, `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def realm_compare_flags_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_realm_compare_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_realm_compare_flags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × Val × BitVec 32 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 12) g.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.2.2.1.toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_realm_compare_flags.retTy rv⌝

theorem realm_compare_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "realm_compare_flags" ++ prog.globalEnv).lookup "strncasecmp" = none)
    (hce0 : enumConst? prog.tags "strncasecmp" = none)
    (hcp0 : prog.fnProtos "strncasecmp" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "strncasecmp" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "realm_compare_flags" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce1 : enumConst? prog.tags "memcmp" = none)
    (hcp1 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_principal_data") "realm" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "realm_compare_flags" Krb5.LibKrb5Krb.PrincComp.sourceTU_fn_realm_compare_flags (realm_compare_flags_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, q, v0, v2, v1, v3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbPrincComp

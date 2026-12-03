import OpenLDAP.Code.libraries.libldap.«ldif.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/ldif.c`: bodies that call functions

`ldif_put`, `ldif_sput`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenLDAP/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred2.LibldapLdif

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldif_put`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldif_put_wrap`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldif_put_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_put.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_put.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_put.retTy rv⌝

theorem ldif_put_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldif_put" ++ prog.globalEnv).lookup "ldif_put_wrap" = none)
    (hce0 : enumConst? prog.tags "ldif_put_wrap" = none)
    (hcp0 : prog.fnProtos "ldif_put_wrap" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldif_put_wrap" (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "ldif_put" OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_put (ldif_put_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha1
  subst _ha2
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldif_sput`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldif_sput_wrap`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldif_sput_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_sput.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_sput.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_sput.retTy rv⌝

theorem ldif_sput_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldif_sput" ++ prog.globalEnv).lookup "ldif_sput_wrap" = none)
    (hce0 : enumConst? prog.tags "ldif_sput_wrap" = none)
    (hcp0 : prog.fnProtos "ldif_sput_wrap" = some ((PCMFnSpec.handed [(.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldif_sput_wrap" (PCMFnSpec.handed [(.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldif_sput" OpenLDAP.Libldap.Ldif.sourceTU_fn_ldif_sput (ldif_sput_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapLdif

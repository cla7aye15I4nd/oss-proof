import Krb5.Code.src.util.support.«fake-addrinfo.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/support/fake-addrinfo.c`: bodies that call functions

`krb5int_freeaddrinfo`, `krb5int_gai_strerror`, `krb5int_getaddrinfo`, `krb5int_getnameinfo`,
`my_fake_freeaddrinfo`, `my_fake_getaddrinfo`, `system_freeaddrinfo`, `system_getaddrinfo`.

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

namespace Krb5.Proof.Inferred2.UtilSupportFakeAddrinfo

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_freeaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `my_fake_freeaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_freeaddrinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_freeaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_freeaddrinfo.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_freeaddrinfo.retTy rv⌝

theorem krb5int_freeaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_freeaddrinfo" ++ prog.globalEnv).lookup "my_fake_freeaddrinfo" = none)
    (hce0 : enumConst? prog.tags "my_fake_freeaddrinfo" = none)
    (hcp0 : prog.fnProtos "my_fake_freeaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "my_fake_freeaddrinfo" (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5int_freeaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_freeaddrinfo (krb5int_freeaddrinfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_gai_strerror`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gai_strerror`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_gai_strerror_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_gai_strerror.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_gai_strerror.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_gai_strerror.retTy rv⌝

theorem krb5int_gai_strerror_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_gai_strerror" ++ prog.globalEnv).lookup "gai_strerror" = none)
    (hce0 : enumConst? prog.tags "gai_strerror" = none)
    (hcp0 : prog.fnProtos "gai_strerror" = some ((PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gai_strerror" (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "krb5int_gai_strerror" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_gai_strerror (krb5int_gai_strerror_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_getaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `my_fake_getaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_getaddrinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getaddrinfo.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getaddrinfo.retTy rv⌝

theorem krb5int_getaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_getaddrinfo" ++ prog.globalEnv).lookup "my_fake_getaddrinfo" = none)
    (hce0 : enumConst? prog.tags "my_fake_getaddrinfo" = none)
    (hcp0 : prog.fnProtos "my_fake_getaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "my_fake_getaddrinfo" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "krb5int_getaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getaddrinfo (krb5int_getaddrinfo_inferred_spec prog.tags P0) := by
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

/-- `krb5int_getnameinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `getnameinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_getnameinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getnameinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getnameinfo.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32 (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32 (if IntKind.u64.signed = true then g.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.1.toNat : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getnameinfo.retTy rv⌝

theorem krb5int_getnameinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_getnameinfo" ++ prog.globalEnv).lookup "getnameinfo" = none)
    (hce0 : enumConst? prog.tags "getnameinfo" = none)
    (hcp0 : prog.fnProtos "getnameinfo" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "sockaddr"))), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "sockaddr"))), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "sockaddr"))), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "getnameinfo" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "sockaddr"))), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.ptr (.int .i8)), (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "krb5int_getnameinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_krb5int_getnameinfo (krb5int_getnameinfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `my_fake_freeaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `system_freeaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def my_fake_freeaddrinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_freeaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_freeaddrinfo.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_freeaddrinfo.retTy rv⌝

theorem my_fake_freeaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "my_fake_freeaddrinfo" ++ prog.globalEnv).lookup "system_freeaddrinfo" = none)
    (hce0 : enumConst? prog.tags "system_freeaddrinfo" = none)
    (hcp0 : prog.fnProtos "system_freeaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "system_freeaddrinfo" (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "my_fake_freeaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_freeaddrinfo (my_fake_freeaddrinfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `my_fake_getaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `system_getaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def my_fake_getaddrinfo_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_getaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_getaddrinfo.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "addrinfo")) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_getaddrinfo.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "addrinfo")) g.2.2.2.2.2.2.2.2.2.1

theorem my_fake_getaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "my_fake_getaddrinfo" ++ prog.globalEnv).lookup "system_getaddrinfo" = none)
    (hce0 : enumConst? prog.tags "system_getaddrinfo" = none)
    (hcp0 : prog.fnProtos "system_getaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "system_getaddrinfo" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "my_fake_getaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_my_fake_getaddrinfo (my_fake_getaddrinfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0⟩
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

/-- `system_freeaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `freeaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def system_freeaddrinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_freeaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_freeaddrinfo.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_freeaddrinfo.retTy rv⌝

theorem system_freeaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "system_freeaddrinfo" ++ prog.globalEnv).lookup "freeaddrinfo" = none)
    (hce0 : enumConst? prog.tags "freeaddrinfo" = none)
    (hcp0 : prog.fnProtos "freeaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "freeaddrinfo" (PCMFnSpec.handed [(.ptr (.structTy "addrinfo"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "system_freeaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_freeaddrinfo (system_freeaddrinfo_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `system_getaddrinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `getaddrinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def system_getaddrinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_getaddrinfo.params.map (·.ty)
  retTy := Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_getaddrinfo.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_getaddrinfo.retTy rv⌝

theorem system_getaddrinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "system_getaddrinfo" ++ prog.globalEnv).lookup "getaddrinfo" = none)
    (hce0 : enumConst? prog.tags "getaddrinfo" = none)
    (hcp0 : prog.fnProtos "getaddrinfo" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "getaddrinfo" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.structTy "addrinfo"))), (.ptr (.ptr (.structTy "addrinfo")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "system_getaddrinfo" Krb5.UtilSupport.FakeAddrinfo.sourceTU_fn_system_getaddrinfo (system_getaddrinfo_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.UtilSupportFakeAddrinfo

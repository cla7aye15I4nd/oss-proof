import OpenLDAP.Code.libraries.liblber.«io.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/liblber/io.c`: bodies that call functions

`ber_alloc`, `ber_flush`, `ber_free`, `ber_init_w_nullc`, `der_alloc`.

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

namespace OpenLDAP.Proof.Inferred2.LiblberIo

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_alloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_alloc_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_alloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_alloc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_alloc.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_alloc.retTy rv⌝

theorem ber_alloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_alloc" ++ prog.globalEnv).lookup "ber_alloc_t" = none)
    (hce0 : enumConst? prog.tags "ber_alloc_t" = none)
    (hcp0 : prog.fnProtos "ber_alloc_t" = some ((PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_alloc_t" (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0)) :
    PCMBodyValid prog cfg ext n "ber_alloc" OpenLDAP.Liblber.Io.sourceTU_fn_ber_alloc (ber_alloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_flush`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_flush2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_flush_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_flush.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_flush.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)] ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_flush.retTy rv⌝

theorem ber_flush_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_flush" ++ prog.globalEnv).lookup "ber_flush2" = none)
    (hce0 : enumConst? prog.tags "ber_flush2" = none)
    (hcp0 : prog.fnProtos "ber_flush2" = some ((PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "BerElement" (.structTy "berelement"))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "BerElement" (.structTy "berelement"))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "BerElement" (.structTy "berelement"))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_flush2" (PCMFnSpec.handed [(.ptr (.typedef "Sockbuf" (.structTy "sockbuf"))), (.ptr (.typedef "BerElement" (.structTy "berelement"))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ber_flush" OpenLDAP.Liblber.Io.sourceTU_fn_ber_flush (ber_flush_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_free_buf`, `ber_memfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_free.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_free.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_free.retTy rv⌝

theorem ber_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_free" ++ prog.globalEnv).lookup "ber_free_buf" = none)
    (hce0 : enumConst? prog.tags "ber_free_buf" = none)
    (hcp0 : prog.fnProtos "ber_free_buf" = some ((PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_free_buf" (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement")))] false .void P0))
    (hcl1 : (prog.fnStatics "ber_free" ++ prog.globalEnv).lookup "ber_memfree_x" = none)
    (hce1 : enumConst? prog.tags "ber_memfree_x" = none)
    (hcp1 : prog.fnProtos "ber_memfree_x" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ber_memfree_x" (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "ber_free" OpenLDAP.Liblber.Io.sourceTU_fn_ber_free (ber_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

/-- `ber_init_w_nullc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_init_w_nullc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_init_w_nullc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_init_w_nullc.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null, Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_init_w_nullc.retTy rv⌝

theorem ber_init_w_nullc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_init_w_nullc" ++ prog.globalEnv).lookup "ber_init2" = none)
    (hce0 : enumConst? prog.tags "ber_init2" = none)
    (hcp0 : prog.fnProtos "ber_init2" = some ((PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.structTy "berval")), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.structTy "berval")), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.structTy "berval")), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_init2" (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.structTy "berval")), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_init_w_nullc" OpenLDAP.Liblber.Io.sourceTU_fn_ber_init_w_nullc (ber_init_w_nullc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `der_alloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_alloc_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def der_alloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_der_alloc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_der_alloc.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_der_alloc.retTy rv⌝

theorem der_alloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "der_alloc" ++ prog.globalEnv).lookup "ber_alloc_t" = none)
    (hce0 : enumConst? prog.tags "ber_alloc_t" = none)
    (hcp0 : prog.fnProtos "ber_alloc_t" = some ((PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_alloc_t" (PCMFnSpec.handed [(.int .i32)] false (.ptr (.typedef "BerElement" (.structTy "berelement"))) P0)) :
    PCMBodyValid prog cfg ext n "der_alloc" OpenLDAP.Liblber.Io.sourceTU_fn_der_alloc (der_alloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LiblberIo

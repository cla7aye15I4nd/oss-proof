import Krb5.Code.src.lib.gssapi.generic.«disp_com_err_status.c»
import Krb5.Proof.Inferred.UtilSupportK5buf
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/generic/disp_com_err_status.c`: bodies that call functions

`gssalloc_calloc`, `gssalloc_free`, `gssalloc_malloc`, `gssalloc_realloc`, `k5buf_to_gss`.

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

namespace Krb5.Proof.Inferred2.LibGssapiGenericDispComErrStatus

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssalloc_calloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssalloc_calloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_calloc.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_calloc.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.1, Val.int IntKind.u64 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_calloc.retTy rv⌝

theorem gssalloc_calloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssalloc_calloc" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "gssalloc_calloc" Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_calloc (gssalloc_calloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssalloc_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssalloc_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_free.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_free.retTy rv⌝

theorem gssalloc_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssalloc_free" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "gssalloc_free" Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_free (gssalloc_free_inferred_spec prog.tags P0) := by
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

/-- `gssalloc_malloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssalloc_malloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_malloc.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_malloc.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_malloc.retTy rv⌝

theorem gssalloc_malloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssalloc_malloc" ++ prog.globalEnv).lookup "malloc" = none)
    (hce0 : enumConst? prog.tags "malloc" = none)
    (hcp0 : prog.fnProtos "malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "gssalloc_malloc" Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_malloc (gssalloc_malloc_inferred_spec prog.tags P0) := by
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

/-- `gssalloc_realloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `realloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssalloc_realloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_realloc.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_realloc.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_realloc.retTy rv⌝

theorem gssalloc_realloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssalloc_realloc" ++ prog.globalEnv).lookup "realloc" = none)
    (hce0 : enumConst? prog.tags "realloc" = none)
    (hcp0 : prog.fnProtos "realloc" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "realloc" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "gssalloc_realloc" Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_gssalloc_realloc (gssalloc_realloc_inferred_spec prog.tags P0) := by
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

/-- `k5buf_to_gss`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_buf_status`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5buf_to_gss_inferred_spec (tags : TypeEnv) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_k5buf_to_gss.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_k5buf_to_gss.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 64 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.enumTy "k5buftype" true) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.ptr .void) ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "k5buf")))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_k5buf_to_gss.retTy rv⌝

theorem k5buf_to_gss_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5buf_to_gss" ++ prog.globalEnv).lookup "k5_buf_status" = none)
    (hce0 : enumConst? prog.tags "k5_buf_status" = none)
    (hcp0 : prog.fnProtos "k5_buf_status" = some ((Krb5.Proof.Inferred.UtilSupportK5buf.k5_buf_status_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.UtilSupportK5buf.k5_buf_status_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.UtilSupportK5buf.k5_buf_status_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_status" (Krb5.Proof.Inferred.UtilSupportK5buf.k5_buf_status_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "k5buf_to_gss" ++ prog.globalEnv).lookup "memset" = none)
    (hce1 : enumConst? prog.tags "memset" = none)
    (hcp1 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "k5buf") "len" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void)))
    (hfl3 : fieldLayout? prog.tags (.structTy "k5buf") "data" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "k5buf_to_gss" Krb5.LibGssapiGeneric.DispComErrStatus.sourceTU_fn_k5buf_to_gss (k5buf_to_gss_inferred_spec prog.tags P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v4, v2, gc0⟩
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

end Krb5.Proof.Inferred2.LibGssapiGenericDispComErrStatus

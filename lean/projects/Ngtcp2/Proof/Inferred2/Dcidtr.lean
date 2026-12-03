import Ngtcp2.Code.lib.«ngtcp2_dcidtr.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_dcidtr.c`: bodies that call functions

`ngtcp2_dcidtr_bound_full`, `ngtcp2_dcidtr_bound_len`, `ngtcp2_dcidtr_clear_retired_dcid`,
`ngtcp2_dcidtr_get_tracked_active_cid_token`, `ngtcp2_dcidtr_retired_len`,
`ngtcp2_dcidtr_unused_empty`, `ngtcp2_dcidtr_unused_full`, `ngtcp2_dcidtr_unused_len`,
`ngtcp2_dcidtr_unused_or_bound_len`, `ngtcp2_dcidtr_verify_cid_uniqueness`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Dcidtr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_dcidtr_bound_full`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_full`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_bound_full_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_full.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_full.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1712 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1712 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_full.retTy rv⌝

theorem ngtcp2_dcidtr_bound_full_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_bound_full" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_full" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_full" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_full" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_full" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "bound" = some (1712, (.typedef "ngtcp2_static_ringbuf_dcid_bound" (.structTy "ngtcp2_static_ringbuf_dcid_bound"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_bound") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_bound_full" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_full (ngtcp2_dcidtr_bound_full_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_bound_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_bound_len_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_len.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_len.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1712 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1712 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_len.retTy rv⌝

theorem ngtcp2_dcidtr_bound_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_bound_len" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "bound" = some (1712, (.typedef "ngtcp2_static_ringbuf_dcid_bound" (.structTy "ngtcp2_static_ringbuf_dcid_bound"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_bound") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_bound_len" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_bound_len (ngtcp2_dcidtr_bound_len_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_clear_retired_dcid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_resize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_clear_retired_dcid_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_clear_retired_dcid.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_clear_retired_dcid.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2592 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 2592 + 0) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_clear_retired_dcid.retTy rv⌝

theorem ngtcp2_dcidtr_clear_retired_dcid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_clear_retired_dcid" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_resize" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_resize" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_resize" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_resize" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "retired" = some (2592, (.typedef "ngtcp2_static_ringbuf_dcid_retired" (.structTy "ngtcp2_static_ringbuf_dcid_retired"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_retired") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_clear_retired_dcid" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_clear_retired_dcid (ngtcp2_dcidtr_clear_retired_dcid_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_get_tracked_active_cid_token`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_dcidtr_get_tracked_active_cid_token_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_get_tracked_active_cid_token.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_get_tracked_active_cid_token.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 3704 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3704) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 + 3192 +       memberBit 0         (if           ((CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")).array               (some 8)).bitWidth?.isSome =            true then          max 1           (alignofTy tags            ((CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")).array (some 8)))         else          sizeofTy tags           ((CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")).array (some 8)))         (max 1          (alignofTy tags           ((CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")).array (some 8))))         ((CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")).array (some 8)).bitWidth? /        8) :     Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int))).toNat :       Int)) *     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.u64.signed = true then         (BitVec.ofNat 64           (sizeofTy tags (CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")))).toInt        else         (↑(BitVec.ofNat 64             (sizeofTy tags              (CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")))).toNat :          Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofNat 64             (sizeofTy tags (CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")))).toInt          else           (↑(BitVec.ofNat 64               (sizeofTy tags                (CTy.typedef "ngtcp2_cid_token3" (CTy.structTy "ngtcp2_cid_token3")))).toNat :            Int))).toNat :       Int)))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_get_tracked_active_cid_token.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3704) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1)

theorem ngtcp2_dcidtr_get_tracked_active_cid_token_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_get_tracked_active_cid_token" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "active" = some (3192, (.anonStruct [("cid_tokens", (.array (.typedef "ngtcp2_cid_token3" (.structTy "ngtcp2_cid_token3")) (some 8))), ("len", (.typedef "size_t" (.int .u64)))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("cid_tokens", (.array (.typedef "ngtcp2_cid_token3" (.structTy "ngtcp2_cid_token3")) (some 8))), ("len", (.typedef "size_t" (.int .u64)))]) "len" = some (512, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_get_tracked_active_cid_token" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_get_tracked_active_cid_token (ngtcp2_dcidtr_get_tracked_active_cid_token_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `ngtcp2_dcidtr_retired_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_retired_len_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_retired_len.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_retired_len.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2592 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 2592 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_retired_len.retTy rv⌝

theorem ngtcp2_dcidtr_retired_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_retired_len" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "retired" = some (2592, (.typedef "ngtcp2_static_ringbuf_dcid_retired" (.structTy "ngtcp2_static_ringbuf_dcid_retired"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_retired") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_retired_len" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_retired_len (ngtcp2_dcidtr_retired_len_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_unused_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_unused_empty_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_empty.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_empty.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_empty.retTy rv⌝

theorem ngtcp2_dcidtr_unused_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_unused_empty" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "unused" = some (0, (.typedef "ngtcp2_static_ringbuf_dcid_unused" (.structTy "ngtcp2_static_ringbuf_dcid_unused"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_unused") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_unused_empty" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_empty (ngtcp2_dcidtr_unused_empty_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_unused_full`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_full`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_unused_full_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_full.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_full.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_full.retTy rv⌝

theorem ngtcp2_dcidtr_unused_full_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_unused_full" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_full" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_full" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_full" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_full" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "unused" = some (0, (.typedef "ngtcp2_static_ringbuf_dcid_unused" (.structTy "ngtcp2_static_ringbuf_dcid_unused"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_unused") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_unused_full" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_full (ngtcp2_dcidtr_unused_full_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_unused_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_unused_len_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_len.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_len.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_len.retTy rv⌝

theorem ngtcp2_dcidtr_unused_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_unused_len" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "unused" = some (0, (.typedef "ngtcp2_static_ringbuf_dcid_unused" (.structTy "ngtcp2_static_ringbuf_dcid_unused"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_unused") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_unused_len" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_len (ngtcp2_dcidtr_unused_len_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_dcidtr_unused_or_bound_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ringbuf_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_unused_or_bound_len_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_or_bound_len.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_or_bound_len.retTy
  ghost := BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1712 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int))] ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1712 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_or_bound_len.retTy rv⌝

theorem ngtcp2_dcidtr_unused_or_bound_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_unused_or_bound_len" ++ prog.globalEnv).lookup "ngtcp2_ringbuf_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ringbuf_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ringbuf_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ringbuf_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "unused" = some (0, (.typedef "ngtcp2_static_ringbuf_dcid_unused" (.structTy "ngtcp2_static_ringbuf_dcid_unused"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_unused") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "bound" = some (1712, (.typedef "ngtcp2_static_ringbuf_dcid_bound" (.structTy "ngtcp2_static_ringbuf_dcid_bound"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_bound") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_unused_or_bound_len" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_unused_or_bound_len (ngtcp2_dcidtr_unused_or_bound_len_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_dcidtr_verify_cid_uniqueness`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `verify_cid_uniqueness`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_dcidtr_verify_cid_uniqueness_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_verify_cid_uniqueness.params.map (·.ty)
  retTy := Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_verify_cid_uniqueness.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 1712 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 1712 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_verify_cid_uniqueness.retTy rv⌝

theorem ngtcp2_dcidtr_verify_cid_uniqueness_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_dcidtr_verify_cid_uniqueness" ++ prog.globalEnv).lookup "verify_cid_uniqueness" = none)
    (hce0 : enumConst? prog.tags "verify_cid_uniqueness" = none)
    (hcp0 : prog.fnProtos "verify_cid_uniqueness" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))), (.ptr (.const_ (.typedef "ngtcp2_cid" (.structTy "ngtcp2_cid"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))), (.ptr (.const_ (.typedef "ngtcp2_cid" (.structTy "ngtcp2_cid"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))), (.ptr (.const_ (.typedef "ngtcp2_cid" (.structTy "ngtcp2_cid"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "verify_cid_uniqueness" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))), (.ptr (.const_ (.typedef "ngtcp2_cid" (.structTy "ngtcp2_cid"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "bound" = some (1712, (.typedef "ngtcp2_static_ringbuf_dcid_bound" (.structTy "ngtcp2_static_ringbuf_dcid_bound"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_bound") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_dcidtr") "unused" = some (0, (.typedef "ngtcp2_static_ringbuf_dcid_unused" (.structTy "ngtcp2_static_ringbuf_dcid_unused"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_static_ringbuf_dcid_unused") "rb" = some (0, (.typedef "ngtcp2_ringbuf" (.structTy "ngtcp2_ringbuf")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_dcidtr_verify_cid_uniqueness" Ngtcp2.Dcidtr.sourceTU_fn_ngtcp2_dcidtr_verify_cid_uniqueness (ngtcp2_dcidtr_verify_cid_uniqueness_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Dcidtr

import Curl.Code.lib.«mprintf.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/mprintf.c`: bodies that call functions

`alloc_addn`, `alloc_flush`, `fputc_wrapper`, `fwrite_wrapper`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibMprintf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alloc_addn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_addn`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def alloc_addn_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_alloc_addn.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_alloc_addn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "dynbuf")) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i8) ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_alloc_addn.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "dynbuf")) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i8)

theorem alloc_addn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "alloc_addn" ++ prog.globalEnv).lookup "curlx_dyn_addn" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_addn" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_addn" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_addn" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "asprintf") "b" = some (0, (.ptr (.structTy "dynbuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asprintf") "merr" = some (8, (.int .i8)))
    (hen0 : enumConst? prog.tags "CURLE_TOO_LARGE" = some 100)
    (hgl0 : (prog.fnStatics "alloc_addn" ++ prog.globalEnv).lookup "CURLE_TOO_LARGE" = none) :
    PCMBodyValid prog cfg ext n "alloc_addn" Curl.Lib.Mprintf.sourceTU_fn_alloc_addn (alloc_addn_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alloc_flush`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_addn`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def alloc_flush_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_alloc_flush.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_alloc_flush.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.structTy "dynbuf")) g.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i8) ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [g.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 24) : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_alloc_flush.retTy rv⌝

theorem alloc_flush_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "alloc_flush" ++ prog.globalEnv).lookup "curlx_dyn_addn" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_addn" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_addn" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_addn" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "asprintf") "nstage" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asprintf") "b" = some (0, (.ptr (.structTy "dynbuf"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asprintf") "stage" = some (24, (.array (.int .u8) (some 512))))
    (hfl3 : fieldLayout? prog.tags (.structTy "asprintf") "merr" = some (8, (.int .i8)))
    (hen0 : enumConst? prog.tags "CURLE_TOO_LARGE" = some 100)
    (hgl0 : (prog.fnStatics "alloc_flush" ++ prog.globalEnv).lookup "CURLE_TOO_LARGE" = none) :
    PCMBodyValid prog cfg ext n "alloc_flush" Curl.Lib.Mprintf.sourceTU_fn_alloc_flush (alloc_flush_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fputc_wrapper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fputc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fputc_wrapper_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_fputc_wrapper.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_fputc_wrapper.retTy
  ghost := BitVec 8 × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2.2.2.2.1 ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 8) (.int .u8) ∗
    P0 g.2.2.2.2.2 [Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits (if IntKind.u8.signed = true then g.1.toInt else (↑g.1.toNat : Int))),  g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_fputc_wrapper.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2.2.2.2.1 ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 8) (.int .u8)

theorem fputc_wrapper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fputc_wrapper" ++ prog.globalEnv).lookup "fputc" = none)
    (hce0 : enumConst? prog.tags "fputc" = none)
    (hcp0 : prog.fnProtos "fputc" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fputc" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ioprintf") "fd" = some (0, (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ioprintf") "error" = some (8, .bool)) :
    PCMBodyValid prog cfg ext n "fputc_wrapper" Curl.Lib.Mprintf.sourceTU_fn_fputc_wrapper (fputc_wrapper_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fwrite_wrapper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fwrite`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fwrite_wrapper_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_fwrite_wrapper.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_fwrite_wrapper.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 8) (.int .u8) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64 g.2.2.1, g.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_fwrite_wrapper.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "FILE" (.structTy "_IO_FILE"))) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 8) (.int .u8)

theorem fwrite_wrapper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fwrite_wrapper" ++ prog.globalEnv).lookup "fwrite" = none)
    (hce0 : enumConst? prog.tags "fwrite" = none)
    (hcp0 : prog.fnProtos "fwrite" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fwrite" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ioprintf") "fd" = some (0, (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ioprintf") "error" = some (8, .bool)) :
    PCMBodyValid prog cfg ext n "fwrite_wrapper" Curl.Lib.Mprintf.sourceTU_fn_fwrite_wrapper (fwrite_wrapper_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibMprintf

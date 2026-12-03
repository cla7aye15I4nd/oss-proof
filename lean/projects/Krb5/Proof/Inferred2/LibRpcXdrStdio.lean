import Krb5.Code.src.lib.rpc.«xdr_stdio.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/xdr_stdio.c`: bodies that call functions

`xdrstdio_destroy`, `xdrstdio_getbytes`, `xdrstdio_getpos`, `xdrstdio_putbytes`,
`xdrstdio_setpos`.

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

namespace Krb5.Proof.Inferred2.LibRpcXdrStdio

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdrstdio_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fflush`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xdrstdio_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_destroy.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_destroy.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem xdrstdio_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdrstdio_destroy" ++ prog.globalEnv).lookup "fflush" = none)
    (hce0 : enumConst? prog.tags "fflush" = none)
    (hcp0 : prog.fnProtos "fflush" = some ((PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fflush" (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdrstdio_destroy" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_destroy (xdrstdio_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdrstdio_getbytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fread`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdrstdio_getbytes_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getbytes.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getbytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getbytes.retTy rv⌝

theorem xdrstdio_getbytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdrstdio_getbytes" ++ prog.globalEnv).lookup "fread" = none)
    (hce0 : enumConst? prog.tags "fread" = none)
    (hcp0 : prog.fnProtos "fread" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fread" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdrstdio_getbytes" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getbytes (xdrstdio_getbytes_inferred_spec prog.tags P0) := by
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

/-- `xdrstdio_getpos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ftell`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xdrstdio_getpos_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getpos.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getpos.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getpos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem xdrstdio_getpos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdrstdio_getpos" ++ prog.globalEnv).lookup "ftell" = none)
    (hce0 : enumConst? prog.tags "ftell" = none)
    (hcp0 : prog.fnProtos "ftell" = some ((PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ftell" (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .i64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdrstdio_getpos" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_getpos (xdrstdio_getpos_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdrstdio_putbytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fwrite`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdrstdio_putbytes_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_putbytes.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_putbytes.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_putbytes.retTy rv⌝

theorem xdrstdio_putbytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdrstdio_putbytes" ++ prog.globalEnv).lookup "fwrite" = none)
    (hce0 : enumConst? prog.tags "fwrite" = none)
    (hcp0 : prog.fnProtos "fwrite" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fwrite" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "FILE" (.structTy "_IO_FILE")))] false (.int .u64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdrstdio_putbytes" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_putbytes (xdrstdio_putbytes_inferred_spec prog.tags P0) := by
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

/-- `xdrstdio_setpos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `fseek`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xdrstdio_setpos_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_setpos.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_setpos.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr .void) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1,  Val.int IntKind.i64   (BitVec.ofInt IntKind.i64.bits (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_setpos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.ptr .void) g.2.2.2.2.1

theorem xdrstdio_setpos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdrstdio_setpos" ++ prog.globalEnv).lookup "fseek" = none)
    (hce0 : enumConst? prog.tags "fseek" = none)
    (hcp0 : prog.fnProtos "fseek" = some ((PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE"))), (.int .i64), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE"))), (.int .i64), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE"))), (.int .i64), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fseek" (PCMFnSpec.handed [(.ptr (.typedef "FILE" (.structTy "_IO_FILE"))), (.int .i64), (.int .i32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdrstdio_setpos" Krb5.LibRpc.XdrStdio.sourceTU_fn_xdrstdio_setpos (xdrstdio_setpos_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, gc0⟩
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

end Krb5.Proof.Inferred2.LibRpcXdrStdio

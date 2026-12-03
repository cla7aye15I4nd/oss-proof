import Krb5.Code.src.lib.rpc.«xdr_alloc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/xdr_alloc.c`: bodies that call functions

`gssrpc_xdralloc_create`, `gssrpc_xdralloc_getdata`, `gssrpc_xdralloc_release`,
`xdralloc_destroy`, `xdralloc_getpos`.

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

namespace Krb5.Proof.Inferred2.LibRpcXdrAlloc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdralloc_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpcint_DynCreate`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_xdralloc_create_inferred_spec (tags : TypeEnv) (_b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_create.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_create.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void) ∗
    P0 g.2.2.2 [ofIntCast IntKind.i32   (if IntKind.u64.signed = true then (BitVec.ofNat 64 (IntKind.i8.bits / 8)).toInt   else (↑(BitVec.ofNat 64 (IntKind.i8.bits / 8)).toNat : Int)),  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 4).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.enumTy "xdr_op" true) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.structTy "xdr_ops")) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr .void)

theorem gssrpc_xdralloc_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdralloc_create" ++ prog.globalEnv).lookup "gssrpcint_DynCreate" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynCreate" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynCreate" = some ((PCMFnSpec.handed [(.int .i32), (.int .i32)] false (.typedef "DynObject" (.ptr (.structTy "_DynObject"))) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.int .i32)] false (.typedef "DynObject" (.ptr (.structTy "_DynObject"))) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.int .i32)] false (.typedef "DynObject" (.ptr (.structTy "_DynObject"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynCreate" (PCMFnSpec.handed [(.int .i32), (.int .i32)] false (.typedef "DynObject" (.ptr (.structTy "_DynObject"))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "XDR") "x_ops" = some (8, (.ptr (.structTy "xdr_ops"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void)))
    (hgv2 : (prog.fnStatics "gssrpc_xdralloc_create" ++ prog.globalEnv).lookup "xdralloc_ops" = some (b2, (.structTy "xdr_ops"))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdralloc_create" Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_create (gssrpc_xdralloc_create_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdralloc_getdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpcint_DynGet`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_xdralloc_getdata_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_getdata.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_getdata.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_getdata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem gssrpc_xdralloc_getdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdralloc_getdata" ++ prog.globalEnv).lookup "gssrpcint_DynGet" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynGet" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynGet" = some ((PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.int .i32)] false (.typedef "DynPtr" (.ptr (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.int .i32)] false (.typedef "DynPtr" (.ptr (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.int .i32)] false (.typedef "DynPtr" (.ptr (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynGet" (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject"))), (.int .i32)] false (.typedef "DynPtr" (.ptr (.int .i8))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdralloc_getdata" Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_getdata (gssrpc_xdralloc_getdata_inferred_spec prog.tags P0) := by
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

/-- `gssrpc_xdralloc_release`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpcint_DynRelease`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_xdralloc_release_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_release.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_release.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_release.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem gssrpc_xdralloc_release_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdralloc_release" ++ prog.globalEnv).lookup "gssrpcint_DynRelease" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynRelease" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynRelease" = some ((PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynRelease" (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdralloc_release" Krb5.LibRpc.XdrAlloc.sourceTU_fn_gssrpc_xdralloc_release (gssrpc_xdralloc_release_inferred_spec prog.tags P0) := by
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

/-- `xdralloc_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpcint_DynDestroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xdralloc_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_destroy.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_destroy.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem xdralloc_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdralloc_destroy" ++ prog.globalEnv).lookup "gssrpcint_DynDestroy" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynDestroy" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynDestroy" = some ((PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynDestroy" (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdralloc_destroy" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_destroy (xdralloc_destroy_inferred_spec prog.tags P0) := by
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

/-- `xdralloc_getpos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpcint_DynSize`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def xdralloc_getpos_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_getpos.params.map (·.ty)
  retTy := Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_getpos.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_getpos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem xdralloc_getpos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdralloc_getpos" ++ prog.globalEnv).lookup "gssrpcint_DynSize" = none)
    (hce0 : enumConst? prog.tags "gssrpcint_DynSize" = none)
    (hcp0 : prog.fnProtos "gssrpcint_DynSize" = some ((PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpcint_DynSize" (PCMFnSpec.handed [(.typedef "DynObject" (.ptr (.structTy "_DynObject")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "XDR") "x_private" = some (24, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "xdralloc_getpos" Krb5.LibRpc.XdrAlloc.sourceTU_fn_xdralloc_getpos (xdralloc_getpos_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcXdrAlloc

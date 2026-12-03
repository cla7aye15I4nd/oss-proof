import Rtmpdump.Code.librtmp.«rtmp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `librtmp/rtmp.c`: bodies that call functions

`RTMPSockBuf_Close`, `RTMPSockBuf_Send`, `RTMP_Close`, `RTMP_DeleteStream`, `RTMP_DropRequest`,
`RTMP_ReconnectStream`, `RTMP_Serve`, `RTMP_UpdateBufferMS`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Rtmpdump/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Rtmpdump/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Rtmpdump.Proof.Inferred2.Rtmp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMPSockBuf_Close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `close`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMPSockBuf_Close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Close.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Close.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.int IntKind.i32 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Close.retTy rv⌝

theorem RTMPSockBuf_Close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMPSockBuf_Close" ++ prog.globalEnv).lookup "close" = none)
    (hce0 : enumConst? prog.tags "close" = none)
    (hcp0 : prog.fnProtos "close" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "close" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMPSockBuf") "sb_socket" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMPSockBuf_Close" Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Close (RTMPSockBuf_Close_inferred_spec prog.tags P0) := by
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

/-- `RTMPSockBuf_Send`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `send`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMPSockBuf_Send_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Send.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Send.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.int IntKind.i32 g.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u64 (if IntKind.i32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Send.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1)

theorem RTMPSockBuf_Send_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMPSockBuf_Send" ++ prog.globalEnv).lookup "send" = none)
    (hce0 : enumConst? prog.tags "send" = none)
    (hcp0 : prog.fnProtos "send" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "send" (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMPSockBuf") "sb_socket" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMPSockBuf_Send" Rtmpdump.Rtmp.rtmpTU_fn_RTMPSockBuf_Send (RTMPSockBuf_Send_inferred_spec prog.tags P0) := by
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

/-- `RTMP_Close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `CloseInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_Close_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Close.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Close.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Close.retTy rv⌝

theorem RTMP_Close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_Close" ++ prog.globalEnv).lookup "CloseInternal" = none)
    (hce0 : enumConst? prog.tags "CloseInternal" = none)
    (hcp0 : prog.fnProtos "CloseInternal" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "CloseInternal" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "RTMP_Close" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Close (RTMP_Close_inferred_spec prog.tags P0) := by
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

/-- `RTMP_DeleteStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SendDeleteStream`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_DeleteStream_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DeleteStream.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DeleteStream.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 53 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 53) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 (BitVec.ofNat 64 g.2.2.1.toNat)]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DeleteStream.retTy rv⌝

theorem RTMP_DeleteStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_DeleteStream" ++ prog.globalEnv).lookup "SendDeleteStream" = none)
    (hce0 : enumConst? prog.tags "SendDeleteStream" = none)
    (hcp0 : prog.fnProtos "SendDeleteStream" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.flt .f64)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.flt .f64)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.flt .f64)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SendDeleteStream" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.flt .f64)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_stream_id" = some (24, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMP") "m_bPlaying" = some (53, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "RTMP_DeleteStream" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DeleteStream (RTMP_DeleteStream_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_DropRequest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `AV_erase`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_DropRequest_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DropRequest.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DropRequest.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 60) : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DropRequest.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))) g.2.2.2.2.2.1

theorem RTMP_DropRequest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_DropRequest" ++ prog.globalEnv).lookup "AV_erase" = none)
    (hce0 : enumConst? prog.tags "AV_erase" = none)
    (hcp0 : prog.fnProtos "AV_erase" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))), (.ptr (.int .i32)), (.int .i32), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))), (.ptr (.int .i32)), (.int .i32), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))), (.ptr (.int .i32)), (.int .i32), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "AV_erase" (PCMFnSpec.handed [(.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD"))), (.ptr (.int .i32)), (.int .i32), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_methodCalls" = some (64, (.ptr (.typedef "RTMP_METHOD" (.structTy "RTMP_METHOD")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMP") "m_numCalls" = some (60, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_DropRequest" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_DropRequest (RTMP_DropRequest_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RTMP_ReconnectStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `RTMP_DeleteStream`, `RTMP_SendCreateStream`, `RTMP_ConnectStream`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_ReconnectStream_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_ReconnectStream.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_ReconnectStream.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_ReconnectStream.retTy rv⌝

theorem RTMP_ReconnectStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_ReconnectStream" ++ prog.globalEnv).lookup "RTMP_DeleteStream" = none)
    (hce0 : enumConst? prog.tags "RTMP_DeleteStream" = none)
    (hcp0 : prog.fnProtos "RTMP_DeleteStream" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "RTMP_DeleteStream" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false .void P0))
    (hcl1 : (prog.fnStatics "RTMP_ReconnectStream" ++ prog.globalEnv).lookup "RTMP_SendCreateStream" = none)
    (hce1 : enumConst? prog.tags "RTMP_SendCreateStream" = none)
    (hcp1 : prog.fnProtos "RTMP_SendCreateStream" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "RTMP_SendCreateStream" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "RTMP_ReconnectStream" ++ prog.globalEnv).lookup "RTMP_ConnectStream" = none)
    (hce2 : enumConst? prog.tags "RTMP_ConnectStream" = none)
    (hcp2 : prog.fnProtos "RTMP_ConnectStream" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "RTMP_ConnectStream" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i32)] false (.int .i32) P2)) :
    PCMBodyValid prog cfg ext n "RTMP_ReconnectStream" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_ReconnectStream (RTMP_ReconnectStream_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1, gc2⟩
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

/-- `RTMP_Serve`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `SHandShake`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RTMP_Serve_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Serve.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Serve.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Serve.retTy rv⌝

theorem RTMP_Serve_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_Serve" ++ prog.globalEnv).lookup "SHandShake" = none)
    (hce0 : enumConst? prog.tags "SHandShake" = none)
    (hcp0 : prog.fnProtos "SHandShake" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "SHandShake" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "RTMP_Serve" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_Serve (RTMP_Serve_inferred_spec prog.tags P0) := by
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

/-- `RTMP_UpdateBufferMS`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `RTMP_SendCtrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RTMP_UpdateBufferMS_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UpdateBufferMS.params.map (·.ty)
  retTy := Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UpdateBufferMS.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.i16   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int)),  ofIntCast IntKind.u32 (if IntKind.i32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int)),  ofIntCast IntKind.u32 (if IntKind.i32.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UpdateBufferMS.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1)

theorem RTMP_UpdateBufferMS_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "RTMP_UpdateBufferMS" ++ prog.globalEnv).lookup "RTMP_SendCtrl" = none)
    (hce0 : enumConst? prog.tags "RTMP_SendCtrl" = none)
    (hcp0 : prog.fnProtos "RTMP_SendCtrl" = some ((PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i16), (.int .u32), (.int .u32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i16), (.int .u32), (.int .u32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i16), (.int .u32), (.int .u32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "RTMP_SendCtrl" (PCMFnSpec.handed [(.ptr (.typedef "RTMP" (.structTy "RTMP"))), (.int .i16), (.int .u32), (.int .u32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "RTMP") "m_stream_id" = some (24, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "RTMP") "m_nBufferMS" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RTMP_UpdateBufferMS" Rtmpdump.Rtmp.rtmpTU_fn_RTMP_UpdateBufferMS (RTMP_UpdateBufferMS_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Rtmpdump.Proof.Inferred2.Rtmp

import Curl.Code.lib.«transfer.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/transfer.c`: bodies that call functions

`Curl_xfer_flush`, `Curl_xfer_setup_nop`, `Curl_xfer_setup_recv`, `Curl_xfer_setup_send`,
`Curl_xfer_setup_sendrecv`, `Curl_xfer_write_done`.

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

namespace Curl.Proof.Inferred2.LibTransfer

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_xfer_flush`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_flush`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_xfer_flush_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_flush.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_flush.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 216) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_flush.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)))

theorem Curl_xfer_flush_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_flush" ++ prog.globalEnv).lookup "Curl_cfchain_flush" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_flush" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_flush" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_flush" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfchain"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "chain" = some (216, (.structTy "Curl_cfchain"))) :
    PCMBodyValid prog cfg ext n "Curl_xfer_flush" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_flush (Curl_xfer_flush_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_xfer_setup_nop`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xfer_setup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_xfer_setup_nop_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_nop.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_nop.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  ofIntCast IntKind.i64   (if (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).signed = true then    (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits      (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits        (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_nop.retTy rv⌝

theorem Curl_xfer_setup_nop_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_setup_nop" ++ prog.globalEnv).lookup "xfer_setup" = none)
    (hce0 : enumConst? prog.tags "xfer_setup" = none)
    (hcp0 : prog.fnProtos "xfer_setup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xfer_setup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_xfer_setup_nop" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_nop (Curl_xfer_setup_nop_inferred_spec prog.tags P0) := by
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

/-- `Curl_xfer_setup_recv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xfer_setup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_xfer_setup_recv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_recv.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_recv.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1), Val.int IntKind.i64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_recv.retTy rv⌝

theorem Curl_xfer_setup_recv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_setup_recv" ++ prog.globalEnv).lookup "xfer_setup" = none)
    (hce0 : enumConst? prog.tags "xfer_setup" = none)
    (hcp0 : prog.fnProtos "xfer_setup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xfer_setup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_xfer_setup_recv" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_recv (Curl_xfer_setup_recv_inferred_spec prog.tags P0) := by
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

/-- `Curl_xfer_setup_send`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xfer_setup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_xfer_setup_send_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_send.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_send.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  ofIntCast IntKind.i64   (if (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).signed = true then    (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits      (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt   else    (↑(BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits        (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_send.retTy rv⌝

theorem Curl_xfer_setup_send_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_setup_send" ++ prog.globalEnv).lookup "xfer_setup" = none)
    (hce0 : enumConst? prog.tags "xfer_setup" = none)
    (hcp0 : prog.fnProtos "xfer_setup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xfer_setup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_xfer_setup_send" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_send (Curl_xfer_setup_send_inferred_spec prog.tags P0) := by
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

/-- `Curl_xfer_setup_sendrecv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xfer_setup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_xfer_setup_sendrecv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_sendrecv.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_sendrecv.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1), Val.int IntKind.i64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_sendrecv.retTy rv⌝

theorem Curl_xfer_setup_sendrecv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_setup_sendrecv" ++ prog.globalEnv).lookup "xfer_setup" = none)
    (hce0 : enumConst? prog.tags "xfer_setup" = none)
    (hcp0 : prog.fnProtos "xfer_setup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xfer_setup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, .bool, (.typedef "curl_off_t" (.int .i64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_xfer_setup_sendrecv" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_setup_sendrecv (Curl_xfer_setup_sendrecv_inferred_spec prog.tags P0) := by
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

/-- `Curl_xfer_write_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cw_out_done`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_xfer_write_done_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_done.params.map (·.ty)
  retTy := Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_done.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_done.retTy rv⌝

theorem Curl_xfer_write_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_xfer_write_done" ++ prog.globalEnv).lookup "Curl_cw_out_done" = none)
    (hce0 : enumConst? prog.tags "Curl_cw_out_done" = none)
    (hcp0 : prog.fnProtos "Curl_cw_out_done" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cw_out_done" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_xfer_write_done" Curl.Lib.Transfer.sourceTU_fn_Curl_xfer_write_done (Curl_xfer_write_done_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibTransfer

import Curl.Code.lib.«select.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/select.c`: bodies that call functions

`Curl_pollfds_add_sock`, `Curl_pollset_set`.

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

namespace Curl.Proof.Inferred2.LibSelect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pollfds_add_sock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cpfds_add_sock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pollfds_add_sock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Select.sourceTU_fn_Curl_pollfds_add_sock.params.map (·.ty)
  retTy := Curl.Lib.Select.sourceTU_fn_Curl_pollfds_add_sock.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 16 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i16 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.int IntKind.i16 g.2.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Select.sourceTU_fn_Curl_pollfds_add_sock.retTy rv⌝

theorem Curl_pollfds_add_sock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pollfds_add_sock" ++ prog.globalEnv).lookup "cpfds_add_sock" = none)
    (hce0 : enumConst? prog.tags "cpfds_add_sock" = none)
    (hcp0 : prog.fnProtos "cpfds_add_sock" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_pollfds")), (.typedef "curl_socket_t" (.int .i32)), (.int .i16), .bool] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_pollfds")), (.typedef "curl_socket_t" (.int .i32)), (.int .i16), .bool] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_pollfds")), (.typedef "curl_socket_t" (.int .i32)), (.int .i16), .bool] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cpfds_add_sock" (PCMFnSpec.handed [(.ptr (.structTy "curl_pollfds")), (.typedef "curl_socket_t" (.int .i32)), (.int .i16), .bool] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_pollfds_add_sock" Curl.Lib.Select.sourceTU_fn_Curl_pollfds_add_sock (Curl_pollfds_add_sock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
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

/-- `Curl_pollset_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_pollset_change`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_pollset_set_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Select.sourceTU_fn_Curl_pollset_set.params.map (·.ty)
  retTy := Curl.Lib.Select.sourceTU_fn_Curl_pollset_set.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 8 × BitVec 8 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .u8 g.2.2.2.2.2.1, .int .u8 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)) |||    BitVec.ofInt IntKind.i32.bits     (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Select.sourceTU_fn_Curl_pollset_set.retTy rv⌝

theorem Curl_pollset_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_pollset_set" ++ prog.globalEnv).lookup "Curl_pollset_change" = none)
    (hce0 : enumConst? prog.tags "Curl_pollset_change" = none)
    (hcp0 : prog.fnProtos "Curl_pollset_change" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pollset_change" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_pollset_set" Curl.Lib.Select.sourceTU_fn_Curl_pollset_set (Curl_pollset_set_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, gc0, gc1, gc2, gc3, gc4, gc5, gc6, gc7, gc8, gc9, gc10, gc11, gc12, gc13, gc14, gc15⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

end Curl.Proof.Inferred2.LibSelect

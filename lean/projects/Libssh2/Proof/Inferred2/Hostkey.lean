import Libssh2.Code.src.«hostkey.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/hostkey.c`: bodies that call functions

`hostkey_type`, `libssh2_session_hostkey`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libssh2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred2.Hostkey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `hostkey_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def hostkey_type_inferred_spec (_tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) (b5 : BlockId) (b6 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Hostkey.sourceTU_fn_hostkey_type.params.map (·.ty)
  retTy := Libssh2.Hostkey.sourceTU_fn_hostkey_type.retTy
  ghost := BlockId × Nat × BitVec 64 × G0 × G0 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr b2 0, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 11).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 11).toNat : Int))] ∗
    P0 g.2.2.2.2.1 [Val.ptr b3 0, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 15).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 15).toNat : Int))] ∗
    P0 g.2.2.2.2.2.1 [Val.ptr b4 0, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 23).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 23).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr b5 0, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 23).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 23).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr b6 0, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 23).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 23).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Hostkey.sourceTU_fn_hostkey_type.retTy rv⌝

theorem hostkey_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hgv2 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "rsa" = some (b2, (.array (.const_ (.int .u8)) (some 11))))
    (hgv3 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "ed25519" = some (b3, (.array (.const_ (.int .u8)) (some 15))))
    (hgv4 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "ecdsa_256" = some (b4, (.array (.const_ (.int .u8)) (some 23))))
    (hgv5 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "ecdsa_384" = some (b5, (.array (.const_ (.int .u8)) (some 23))))
    (hgv6 : (prog.fnStatics "hostkey_type" ++ prog.globalEnv).lookup "ecdsa_521" = some (b6, (.array (.const_ (.int .u8)) (some 23)))) :
    PCMBodyValid prog cfg ext n "hostkey_type" Libssh2.Hostkey.sourceTU_fn_hostkey_type (hostkey_type_inferred_spec prog.tags b2 b3 b4 b5 b6 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_session_hostkey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hostkey_type`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_session_hostkey_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Hostkey.sourceTU_fn_libssh2_session_hostkey.params.map (·.ty)
  retTy := Libssh2.Hostkey.sourceTU_fn_libssh2_session_hostkey.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 208 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 200) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.2.1.toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Hostkey.sourceTU_fn_libssh2_session_hostkey.retTy rv⌝

theorem libssh2_session_hostkey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_session_hostkey" ++ prog.globalEnv).lookup "hostkey_type" = none)
    (hce0 : enumConst? prog.tags "hostkey_type" = none)
    (hcp0 : prog.fnProtos "hostkey_type" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hostkey_type" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey_len" = some (208, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_LIBSSH2_SESSION") "server_hostkey" = some (200, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "libssh2_session_hostkey" Libssh2.Hostkey.sourceTU_fn_libssh2_session_hostkey (libssh2_session_hostkey_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v0, gc0⟩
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

end Libssh2.Proof.Inferred2.Hostkey

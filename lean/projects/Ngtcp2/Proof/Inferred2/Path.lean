import Ngtcp2.Code.lib.«ngtcp2_path.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_path.c`: bodies that call functions

`ngtcp2_path_storage_init`.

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

namespace Ngtcp2.Proof.Inferred2.Path

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_path_storage_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_addr_init`, `ngtcp2_addr_copy_byte`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_path_storage_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Path.sourceTU_fn_ngtcp2_path_storage_init.params.map (·.ty)
  retTy := Ngtcp2.Path.sourceTU_fn_ngtcp2_path_storage_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 40) : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 16) : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 68) : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0 + 16) : Int)), Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Path.sourceTU_fn_ngtcp2_path_storage_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr .void)

theorem ngtcp2_path_storage_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_path_storage_init" ++ prog.globalEnv).lookup "ngtcp2_addr_init" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_addr_init" = none)
    (hcp0 : prog.fnProtos "ngtcp2_addr_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false (.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false (.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false (.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_addr_init" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false (.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))) P0))
    (hcl1 : (prog.fnStatics "ngtcp2_path_storage_init" ++ prog.globalEnv).lookup "ngtcp2_addr_copy_byte" = none)
    (hce1 : enumConst? prog.tags "ngtcp2_addr_copy_byte" = none)
    (hcp1 : prog.fnProtos "ngtcp2_addr_copy_byte" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_addr_copy_byte" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))), (.ptr (.const_ (.typedef "ngtcp2_sockaddr" (.structTy "sockaddr")))), (.typedef "ngtcp2_socklen" (.typedef "socklen_t" (.typedef "__socklen_t" (.int .u32))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_path_storage") "path" = some (0, (.typedef "ngtcp2_path" (.structTy "ngtcp2_path"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_path") "local" = some (0, (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_path_storage") "local_addrbuf" = some (40, (.typedef "ngtcp2_sockaddr_union" (.unionTy "ngtcp2_sockaddr_union"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_path") "remote" = some (16, (.typedef "ngtcp2_addr" (.structTy "ngtcp2_addr"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_path_storage") "remote_addrbuf" = some (68, (.typedef "ngtcp2_sockaddr_union" (.unionTy "ngtcp2_sockaddr_union"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_path") "user_data" = some (32, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ngtcp2_path_storage_init" Ngtcp2.Path.sourceTU_fn_ngtcp2_path_storage_init (ngtcp2_path_storage_init_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Path

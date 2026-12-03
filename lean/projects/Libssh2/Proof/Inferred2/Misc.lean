import Libssh2.Code.src.«misc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/misc.c`: bodies that call functions

`ssh2_err`, `ssh2_string_buf_new`.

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

namespace Libssh2.Proof.Inferred2.Misc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_err`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssh2_err_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_err_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Misc.sourceTU_fn_ssh2_err.params.map (·.ty)
  retTy := Libssh2.Misc.sourceTU_fn_ssh2_err.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Misc.sourceTU_fn_ssh2_err.retTy rv⌝

theorem ssh2_err_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_err" ++ prog.globalEnv).lookup "ssh2_err_flags" = none)
    (hce0 : enumConst? prog.tags "ssh2_err_flags" = none)
    (hcp0 : prog.fnProtos "ssh2_err_flags" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_err_flags" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_err" Libssh2.Misc.sourceTU_fn_ssh2_err (ssh2_err_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_string_buf_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssh2_calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_string_buf_new_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Misc.sourceTU_fn_ssh2_string_buf_new.params.map (·.ty)
  retTy := Libssh2.Misc.sourceTU_fn_ssh2_string_buf_new.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "string_buf")))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Misc.sourceTU_fn_ssh2_string_buf_new.retTy rv⌝

theorem ssh2_string_buf_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_string_buf_new" ++ prog.globalEnv).lookup "ssh2_calloc" = none)
    (hce0 : enumConst? prog.tags "ssh2_calloc" = none)
    (hcp0 : prog.fnProtos "ssh2_calloc" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_calloc" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_string_buf_new" Libssh2.Misc.sourceTU_fn_ssh2_string_buf_new (ssh2_string_buf_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred2.Misc

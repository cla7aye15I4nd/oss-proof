import Libssh2.Code.src.«session.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/session.c`: bodies that call functions

`libssh2_banner_set`, `libssh2_session_set_last_error`, `libssh2_session_startup`,
`session_poll_listener_queued`, `ssh2_default_alloc`, `ssh2_default_free`, `ssh2_default_realloc`.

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

namespace Libssh2.Proof.Inferred2.Session

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_banner_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libssh2_session_banner_set`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_banner_set_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_banner_set.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_banner_set.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_banner_set.retTy rv⌝

theorem libssh2_banner_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_banner_set" ++ prog.globalEnv).lookup "libssh2_session_banner_set" = none)
    (hce0 : enumConst? prog.tags "libssh2_session_banner_set" = none)
    (hcp0 : prog.fnProtos "libssh2_session_banner_set" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libssh2_session_banner_set" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_banner_set" Libssh2.Session.sourceTU_fn_libssh2_banner_set (libssh2_banner_set_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `libssh2_session_set_last_error`: footprint inferred by `pcm_infer_fn`.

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
def libssh2_session_set_last_error_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_set_last_error.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_set_last_error.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_set_last_error.retTy rv⌝

theorem libssh2_session_set_last_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_session_set_last_error" ++ prog.globalEnv).lookup "ssh2_err_flags" = none)
    (hce0 : enumConst? prog.tags "ssh2_err_flags" = none)
    (hcp0 : prog.fnProtos "ssh2_err_flags" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_err_flags" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_session_set_last_error" Libssh2.Session.sourceTU_fn_libssh2_session_set_last_error (libssh2_session_set_last_error_inferred_spec prog.tags P0) := by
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

/-- `libssh2_session_startup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libssh2_session_handshake`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_session_startup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_libssh2_session_startup.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_libssh2_session_startup.retTy
  ghost := BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_libssh2_session_startup.retTy rv⌝

theorem libssh2_session_startup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_session_startup" ++ prog.globalEnv).lookup "libssh2_session_handshake" = none)
    (hce0 : enumConst? prog.tags "libssh2_session_handshake" = none)
    (hcp0 : prog.fnProtos "libssh2_session_handshake" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "libssh2_socket_t" (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "libssh2_socket_t" (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "libssh2_socket_t" (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libssh2_session_handshake" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_SESSION" (.structTy "_LIBSSH2_SESSION"))), (.typedef "libssh2_socket_t" (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_session_startup" Libssh2.Session.sourceTU_fn_libssh2_session_startup (libssh2_session_startup_inferred_spec prog.tags P0) := by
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

/-- `session_poll_listener_queued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssh2_list_first`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def session_poll_listener_queued_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_session_poll_listener_queued.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_session_poll_listener_queued.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 48) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_session_poll_listener_queued.retTy rv⌝

theorem session_poll_listener_queued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "session_poll_listener_queued" ++ prog.globalEnv).lookup "ssh2_list_first" = none)
    (hce0 : enumConst? prog.tags "ssh2_list_first" = none)
    (hcp0 : prog.fnProtos "ssh2_list_first" = some ((PCMFnSpec.handed [(.ptr (.structTy "list_head"))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "list_head"))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "list_head"))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_list_first" (PCMFnSpec.handed [(.ptr (.structTy "list_head"))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_LIBSSH2_LISTENER") "queue" = some (48, (.structTy "list_head"))) :
    PCMBodyValid prog cfg ext n "session_poll_listener_queued" Libssh2.Session.sourceTU_fn_session_poll_listener_queued (session_poll_listener_queued_inferred_spec prog.tags P0) := by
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

/-- `ssh2_default_alloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_default_alloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_ssh2_default_alloc.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_ssh2_default_alloc.retTy
  ghost := BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_ssh2_default_alloc.retTy rv⌝

theorem ssh2_default_alloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_default_alloc" ++ prog.globalEnv).lookup "malloc" = none)
    (hce0 : enumConst? prog.tags "malloc" = none)
    (hcp0 : prog.fnProtos "malloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "malloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_default_alloc" Libssh2.Session.sourceTU_fn_ssh2_default_alloc (ssh2_default_alloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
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

/-- `ssh2_default_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_default_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_ssh2_default_free.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_ssh2_default_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_ssh2_default_free.retTy rv⌝

theorem ssh2_default_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_default_free" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ssh2_default_free" Libssh2.Session.sourceTU_fn_ssh2_default_free (ssh2_default_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `ssh2_default_realloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `realloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_default_realloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Session.sourceTU_fn_ssh2_default_realloc.params.map (·.ty)
  retTy := Libssh2.Session.sourceTU_fn_ssh2_default_realloc.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Session.sourceTU_fn_ssh2_default_realloc.retTy rv⌝

theorem ssh2_default_realloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_default_realloc" ++ prog.globalEnv).lookup "realloc" = none)
    (hce0 : enumConst? prog.tags "realloc" = none)
    (hcp0 : prog.fnProtos "realloc" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "realloc" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_default_realloc" Libssh2.Session.sourceTU_fn_ssh2_default_realloc (ssh2_default_realloc_inferred_spec prog.tags P0) := by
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

end Libssh2.Proof.Inferred2.Session

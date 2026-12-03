import Krb5.Code.src.util.profile.«prof_init.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/profile/prof_init.c`: bodies that call functions

`profile_flush_to_file`, `profile_free_buffer`, `profile_init`, `profile_init_vtable`.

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

namespace Krb5.Proof.Inferred2.UtilProfileProfInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_flush_to_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_flush_file_data_to_file`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_flush_to_file_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_flush_to_file.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_flush_to_file.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val × BitVec 64 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "prf_magic_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.structTy "profile_vtable")) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "prf_magic_t" (.int .i64)) (.int .i64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.structTy "_prf_data_t")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_flush_to_file.retTy rv⌝

theorem profile_flush_to_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_flush_to_file" ++ prog.globalEnv).lookup "profile_flush_file_data_to_file" = none)
    (hce0 : enumConst? prog.tags "profile_flush_file_data_to_file" = none)
    (hcp0 : prog.fnProtos "profile_flush_file_data_to_file" = some ((PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_flush_file_data_to_file" (PCMFnSpec.handed [(.typedef "prf_data_t" (.ptr (.structTy "_prf_data_t"))), (.ptr (.const_ (.int .i8)))] false (.typedef "errcode_t" (.int .i64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_profile_t") "magic" = some (0, (.typedef "prf_magic_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_profile_t") "vt" = some (16, (.ptr (.structTy "profile_vtable"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_profile_t") "first_file" = some (8, (.typedef "prf_file_t" (.ptr (.structTy "_prf_file_t")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_prf_file_t") "magic" = some (0, (.typedef "prf_magic_t" (.int .i64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_prf_file_t") "data" = some (8, (.ptr (.structTy "_prf_data_t")))) :
    PCMBodyValid prog cfg ext n "profile_flush_to_file" Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_flush_to_file (profile_flush_to_file_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v3, v4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_free_buffer`: footprint inferred by `pcm_infer_fn`.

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
def profile_free_buffer_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_free_buffer.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_free_buffer.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_free_buffer.retTy rv⌝

theorem profile_free_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_free_buffer" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "profile_free_buffer" Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_free_buffer (profile_free_buffer_inferred_spec prog.tags P0) := by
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

/-- `profile_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_init_flags`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init.retTy rv⌝

theorem profile_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_init" ++ prog.globalEnv).lookup "profile_init_flags" = none)
    (hce0 : enumConst? prog.tags "profile_init_flags" = none)
    (hcp0 : prog.fnProtos "profile_init_flags" = some ((PCMFnSpec.handed [(.ptr (.typedef "const_profile_filespec_t" (.ptr (.const_ (.int .i8))))), (.int .i32), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "const_profile_filespec_t" (.ptr (.const_ (.int .i8))))), (.int .i32), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "const_profile_filespec_t" (.ptr (.const_ (.int .i8))))), (.int .i32), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_init_flags" (PCMFnSpec.handed [(.ptr (.typedef "const_profile_filespec_t" (.ptr (.const_ (.int .i8))))), (.int .i32), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0)) :
    PCMBodyValid prog cfg ext n "profile_init" Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init (profile_init_inferred_spec prog.tags P0) := by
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

/-- `profile_init_vtable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_module`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def profile_init_vtable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init_vtable.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init_vtable.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init_vtable.retTy rv⌝

theorem profile_init_vtable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "profile_init_vtable" ++ prog.globalEnv).lookup "init_module" = none)
    (hce0 : enumConst? prog.tags "init_module" = none)
    (hcp0 : prog.fnProtos "init_module" = some ((PCMFnSpec.handed [(.ptr (.structTy "profile_vtable")), (.ptr .void), (.typedef "prf_lib_handle_t" (.ptr (.structTy "_prf_lib_handle_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.typedef "errcode_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "profile_vtable")), (.ptr .void), (.typedef "prf_lib_handle_t" (.ptr (.structTy "_prf_lib_handle_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.typedef "errcode_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "profile_vtable")), (.ptr .void), (.typedef "prf_lib_handle_t" (.ptr (.structTy "_prf_lib_handle_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.typedef "errcode_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_module" (PCMFnSpec.handed [(.ptr (.structTy "profile_vtable")), (.ptr .void), (.typedef "prf_lib_handle_t" (.ptr (.structTy "_prf_lib_handle_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.typedef "errcode_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "profile_init_vtable" Krb5.UtilProfile.ProfInit.sourceTU_fn_profile_init_vtable (profile_init_vtable_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

end Krb5.Proof.Inferred2.UtilProfileProfInit

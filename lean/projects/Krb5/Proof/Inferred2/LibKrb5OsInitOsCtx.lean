import Krb5.Code.src.lib.krb5.os.«init_os_ctx.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/os/init_os_ctx.c`: bodies that call functions

`k5_os_init_context`, `krb5_free_config_files`, `krb5_get_default_config_files`,
`krb5_get_profile`.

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

namespace Krb5.Proof.Inferred2.LibKrb5OsInitOsCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_os_init_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_copy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_os_init_context_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_k5_os_init_context.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_k5_os_init_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr (.ptr (.structTy "plugin_file_handle"))) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "krb5_preauth_context" (.ptr (.structTy "krb5_preauth_context_st"))) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 48) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_k5_os_init_context.retTy rv⌝

theorem k5_os_init_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_os_init_context" ++ prog.globalEnv).lookup "profile_copy" = none)
    (hce0 : enumConst? prog.tags "profile_copy" = none)
    (hcp0 : prog.fnProtos "profile_copy" = some ((PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_copy" (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "os_context" = some (16, (.structTy "_krb5_os_context")))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "magic" = some (0, (.typedef "krb5_magic" (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "time_offset" = some (4, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "usec_offset" = some (8, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "os_flags" = some (12, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_os_context") "default_ccname" = some (16, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_context") "libkrb5_plugins" = some (104, (.structTy "plugin_dir_handle")))
    (hfl7 : fieldLayout? prog.tags (.structTy "plugin_dir_handle") "files" = some (0, (.ptr (.ptr (.structTy "plugin_file_handle")))))
    (hfl8 : fieldLayout? prog.tags (.structTy "_krb5_context") "preauth_context" = some (112, (.typedef "krb5_preauth_context" (.ptr (.structTy "krb5_preauth_context_st")))))
    (hfl9 : fieldLayout? prog.tags (.structTy "_krb5_context") "profile" = some (48, (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))) :
    PCMBodyValid prog cfg ext n "k5_os_init_context" Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_k5_os_init_context (k5_os_init_context_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_free_config_files`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free_filespecs`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_config_files_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_free_config_files.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_free_config_files.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_free_config_files.retTy rv⌝

theorem krb5_free_config_files_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_config_files" ++ prog.globalEnv).lookup "free_filespecs" = none)
    (hce0 : enumConst? prog.tags "free_filespecs" = none)
    (hcp0 : prog.fnProtos "free_filespecs" = some ((PCMFnSpec.handed [(.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free_filespecs" (PCMFnSpec.handed [(.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_config_files" Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_free_config_files (krb5_free_config_files_inferred_spec prog.tags P0) := by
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

/-- `krb5_get_default_config_files`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `os_get_default_config_files`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_get_default_config_files_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_default_config_files.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_default_config_files.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_default_config_files.retTy rv⌝

theorem krb5_get_default_config_files_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_get_default_config_files" ++ prog.globalEnv).lookup "os_get_default_config_files" = none)
    (hce0 : enumConst? prog.tags "os_get_default_config_files" = none)
    (hcp0 : prog.fnProtos "os_get_default_config_files" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "os_get_default_config_files" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "profile_filespec_t" (.ptr (.int .i8))))), (.typedef "krb5_boolean" (.int .u32))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_get_default_config_files" Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_default_config_files (krb5_get_default_config_files_inferred_spec prog.tags P0) := by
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

/-- `krb5_get_profile`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `profile_copy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_profile_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_profile.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_profile.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "profile_t" (.ptr (.structTy "_profile_t"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_profile.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "profile_t" (.ptr (.structTy "_profile_t"))) g.2.2.2.2.2.1

theorem krb5_get_profile_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_get_profile" ++ prog.globalEnv).lookup "profile_copy" = none)
    (hce0 : enumConst? prog.tags "profile_copy" = none)
    (hcp0 : prog.fnProtos "profile_copy" = some ((PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).retTy, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).paramTys, (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "profile_copy" (PCMFnSpec.handed [(.typedef "profile_t" (.ptr (.structTy "_profile_t"))), (.ptr (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))] false (.int .i64) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "profile" = some (48, (.typedef "profile_t" (.ptr (.structTy "_profile_t"))))) :
    PCMBodyValid prog cfg ext n "krb5_get_profile" Krb5.LibKrb5Os.InitOsCtx.sourceTU_fn_krb5_get_profile (krb5_get_profile_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5OsInitOsCtx

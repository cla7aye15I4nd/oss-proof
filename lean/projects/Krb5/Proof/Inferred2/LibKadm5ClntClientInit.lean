import Krb5.Code.src.lib.kadm5.clnt.«client_init.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kadm5/clnt/client_init.c`: bodies that call functions

`kadm5_destroy`, `kadm5_init`, `kadm5_init_anonymous`, `kadm5_init_krb5_context`,
`kadm5_init_with_creds`, `kadm5_init_with_password`, `kadm5_init_with_skey`.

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

namespace Krb5.Proof.Inferred2.LibKadm5ClntClientInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free_handle`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_destroy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_destroy.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_destroy.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × Val × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "CLIENT" (.structTy "CLIENT"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_destroy.retTy rv⌝

theorem kadm5_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_destroy" ++ prog.globalEnv).lookup "free_handle" = none)
    (hce0 : enumConst? prog.tags "free_handle" = none)
    (hcp0 : prog.fnProtos "free_handle" = some ((PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free_handle" (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "magic_number" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "struct_version" = some (4, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "api_version" = some (8, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "clnt" = some (32, (.ptr (.typedef "CLIENT" (.structTy "CLIENT")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "cache_name" = some (16, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "lhandle" = some (240, (.ptr (.structTy "_kadm5_server_handle_t")))) :
    PCMBodyValid prog cfg ext n "kadm5_destroy" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_destroy (kadm5_destroy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v4, v3, v5, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.null, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init.retTy rv⌝

theorem kadm5_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init" ++ prog.globalEnv).lookup "init_any" = none)
    (hce0 : enumConst? prog.tags "init_any" = none)
    (hcp0 : prog.fnProtos "init_any" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_any" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hen0 : enumConst? prog.tags "INIT_PASS" = some 0)
    (hgl0 : (prog.fnStatics "kadm5_init" ++ prog.globalEnv).lookup "INIT_PASS" = none) :
    PCMBodyValid prog cfg ext n "kadm5_init" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init (kadm5_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, _x6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha7
  subst _ha8
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_init_anonymous`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_anonymous_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_anonymous.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_anonymous.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int)),  Val.null, Val.null, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_anonymous.retTy rv⌝

theorem kadm5_init_anonymous_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init_anonymous" ++ prog.globalEnv).lookup "init_any" = none)
    (hce0 : enumConst? prog.tags "init_any" = none)
    (hcp0 : prog.fnProtos "init_any" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_any" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hen0 : enumConst? prog.tags "INIT_ANONYMOUS" = some 3)
    (hgl0 : (prog.fnStatics "kadm5_init_anonymous" ++ prog.globalEnv).lookup "INIT_ANONYMOUS" = none) :
    PCMBodyValid prog cfg ext n "kadm5_init_anonymous" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_anonymous (kadm5_init_anonymous_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, b6, o6, b7, o7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha6
  subst _ha7
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_init_krb5_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_init_context`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_krb5_context_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_krb5_context.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_krb5_context.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_krb5_context.retTy rv⌝

theorem kadm5_init_krb5_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init_krb5_context" ++ prog.globalEnv).lookup "krb5_init_context" = none)
    (hce0 : enumConst? prog.tags "krb5_init_context" = none)
    (hcp0 : prog.fnProtos "krb5_init_context" = some ((PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_init_context" (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "kadm5_init_krb5_context" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_krb5_context (kadm5_init_krb5_context_inferred_spec prog.tags P0) := by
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

/-- `kadm5_init_with_creds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_with_creds_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_creds.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_creds.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  Val.null, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_creds.retTy rv⌝

theorem kadm5_init_with_creds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init_with_creds" ++ prog.globalEnv).lookup "init_any" = none)
    (hce0 : enumConst? prog.tags "init_any" = none)
    (hcp0 : prog.fnProtos "init_any" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_any" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hen0 : enumConst? prog.tags "INIT_CREDS" = some 2)
    (hgl0 : (prog.fnStatics "kadm5_init_with_creds" ++ prog.globalEnv).lookup "INIT_CREDS" = none) :
    PCMBodyValid prog cfg ext n "kadm5_init_with_creds" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_creds (kadm5_init_with_creds_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, _x6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha7
  subst _ha8
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_init_with_password`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_with_password_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_password.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_password.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.null, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_password.retTy rv⌝

theorem kadm5_init_with_password_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init_with_password" ++ prog.globalEnv).lookup "init_any" = none)
    (hce0 : enumConst? prog.tags "init_any" = none)
    (hcp0 : prog.fnProtos "init_any" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_any" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hen0 : enumConst? prog.tags "INIT_PASS" = some 0)
    (hgl0 : (prog.fnStatics "kadm5_init_with_password" ++ prog.globalEnv).lookup "INIT_PASS" = none) :
    PCMBodyValid prog cfg ext n "kadm5_init_with_password" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_password (kadm5_init_with_password_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, _x6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha7
  subst _ha8
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_init_with_skey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `init_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_with_skey_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_skey.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_skey.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.null, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_skey.retTy rv⌝

theorem kadm5_init_with_skey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_init_with_skey" ++ prog.globalEnv).lookup "init_any" = none)
    (hce0 : enumConst? prog.tags "init_any" = none)
    (hcp0 : prog.fnProtos "init_any" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "init_any" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.int .i8)), (.enumTy "init_type" true), (.ptr (.int .i8)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.ptr (.int .i8)), (.ptr (.typedef "kadm5_config_params" (.structTy "_kadm5_config_params"))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.ptr (.int .i8))), (.ptr (.ptr .void))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hen0 : enumConst? prog.tags "INIT_SKEY" = some 1)
    (hgl0 : (prog.fnStatics "kadm5_init_with_skey" ++ prog.globalEnv).lookup "INIT_SKEY" = none) :
    PCMBodyValid prog cfg ext n "kadm5_init_with_skey" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_with_skey (kadm5_init_with_skey_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5, _x6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha7
  subst _ha8
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

end Krb5.Proof.Inferred2.LibKadm5ClntClientInit

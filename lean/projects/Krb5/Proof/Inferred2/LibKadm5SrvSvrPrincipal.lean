import Krb5.Code.src.lib.kadm5.srv.«svr_principal.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kadm5/srv/svr_principal.c`: bodies that call functions

`get_policy`, `kadm5_chpass_principal`, `kadm5_create_principal`, `kadm5_delete_principal`,
`kadm5_randkey_principal`, `kadm5_setkey_principal`.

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

namespace Krb5.Proof.Inferred2.LibKadm5SrvSvrPrincipal

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kadm5_get_policy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get_policy_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_get_policy.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_get_policy.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 208 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "krb5_boolean" (.int .u32)) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_get_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "krb5_boolean" (.int .u32))

theorem get_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get_policy" ++ prog.globalEnv).lookup "kadm5_get_policy" = none)
    (hce0 : enumConst? prog.tags "kadm5_get_policy" = none)
    (hcp0 : prog.fnProtos "kadm5_get_policy" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_policy_t" (.ptr (.int .i8))), (.typedef "kadm5_policy_ent_t" (.ptr (.structTy "_kadm5_policy_ent_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_policy_t" (.ptr (.int .i8))), (.typedef "kadm5_policy_ent_t" (.ptr (.structTy "_kadm5_policy_ent_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_policy_t" (.ptr (.int .i8))), (.typedef "kadm5_policy_ent_t" (.ptr (.structTy "_kadm5_policy_ent_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kadm5_get_policy" (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_policy_t" (.ptr (.int .i8))), (.typedef "kadm5_policy_ent_t" (.ptr (.structTy "_kadm5_policy_ent_t")))] false (.typedef "kadm5_ret_t" (.int .i64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "lhandle" = some (208, (.ptr (.structTy "_kadm5_server_handle_t")))) :
    PCMBodyValid prog cfg ext n "get_policy" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_get_policy (get_policy_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_chpass_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kadm5_chpass_principal_3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_chpass_principal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_chpass_principal.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_chpass_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_chpass_principal.retTy rv⌝

theorem kadm5_chpass_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_chpass_principal" ++ prog.globalEnv).lookup "kadm5_chpass_principal_3" = none)
    (hce0 : enumConst? prog.tags "kadm5_chpass_principal_3" = none)
    (hcp0 : prog.fnProtos "kadm5_chpass_principal_3" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kadm5_chpass_principal_3" (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "kadm5_chpass_principal" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_chpass_principal (kadm5_chpass_principal_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_create_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kadm5_create_principal_3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_create_principal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_create_principal.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_create_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i64 g.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_create_principal.retTy rv⌝

theorem kadm5_create_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_create_principal" ++ prog.globalEnv).lookup "kadm5_create_principal_3" = none)
    (hce0 : enumConst? prog.tags "kadm5_create_principal_3" = none)
    (hcp0 : prog.fnProtos "kadm5_create_principal_3" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_principal_ent_t" (.ptr (.structTy "_kadm5_principal_ent_t"))), (.int .i64), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_principal_ent_t" (.ptr (.structTy "_kadm5_principal_ent_t"))), (.int .i64), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_principal_ent_t" (.ptr (.structTy "_kadm5_principal_ent_t"))), (.int .i64), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kadm5_create_principal_3" (PCMFnSpec.handed [(.ptr .void), (.typedef "kadm5_principal_ent_t" (.ptr (.structTy "_kadm5_principal_ent_t"))), (.int .i64), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.int .i8))] false (.typedef "kadm5_ret_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "kadm5_create_principal" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_create_principal (kadm5_create_principal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_delete_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_clear_error_message`, `krb5_principal_compare`, `k5_kadm5_hook_remove`, `kdb_delete_entry`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_delete_principal_inferred_spec (tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_delete_principal.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_delete_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × Val × Val × Val × Val × Val × G0 × G1 × G2 × G3 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 232 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 208) g.2.2.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.2.1 (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st")))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt 32 0), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt 32 1), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_delete_principal.retTy rv⌝

theorem kadm5_delete_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "krb5_clear_error_message" = none)
    (hce0 : enumConst? prog.tags "krb5_clear_error_message" = none)
    (hcp0 : prog.fnProtos "krb5_clear_error_message" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_clear_error_message" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P0))
    (hcl1 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "krb5_principal_compare" = none)
    (hce1 : enumConst? prog.tags "krb5_principal_compare" = none)
    (hcp1 : prog.fnProtos "krb5_principal_compare" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_principal_compare" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "k5_kadm5_hook_remove" = none)
    (hce2 : enumConst? prog.tags "k5_kadm5_hook_remove" = none)
    (hcp2 : prog.fnProtos "k5_kadm5_hook_remove" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st")))), (.int .i32), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "kadm5_ret_t" (.int .i64)) P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st")))), (.int .i32), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "kadm5_ret_t" (.int .i64)) P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st")))), (.int .i32), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "kadm5_ret_t" (.int .i64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_kadm5_hook_remove" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st")))), (.int .i32), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "kadm5_ret_t" (.int .i64)) P2))
    (hcl3 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "kdb_delete_entry" = none)
    (hce3 : enumConst? prog.tags "kdb_delete_entry" = none)
    (hcp3 : prog.fnProtos "kdb_delete_entry" = some ((PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).retTy, (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).paramTys, (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "kdb_delete_entry" (PCMFnSpec.handed [(.typedef "kadm5_server_handle_t" (.ptr (.structTy "_kadm5_server_handle_t"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "magic_number" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "struct_version" = some (4, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "api_version" = some (8, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "current_caller" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "lhandle" = some (208, (.ptr (.structTy "_kadm5_server_handle_t"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "context" = some (16, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "hook_handles" = some (232, (.ptr (.typedef "kadm5_hook_handle" (.ptr (.structTy "kadm5_hook_handle_st"))))))
    (hen0 : enumConst? prog.tags "KADM5_HOOK_STAGE_PRECOMMIT" = some 0)
    (hgl0 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "KADM5_HOOK_STAGE_PRECOMMIT" = none)
    (hen1 : enumConst? prog.tags "KADM5_HOOK_STAGE_POSTCOMMIT" = some 1)
    (hgl1 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "KADM5_HOOK_STAGE_POSTCOMMIT" = none)
    (hgv2 : (prog.fnStatics "kadm5_delete_principal" ++ prog.globalEnv).lookup "master_princ" = some (b2, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "kadm5_delete_principal" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_delete_principal (kadm5_delete_principal_inferred_spec prog.tags b2 P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v5, v3, v4, v7, v6, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `kadm5_randkey_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kadm5_randkey_principal_3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_randkey_principal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_randkey_principal.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_randkey_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_randkey_principal.retTy rv⌝

theorem kadm5_randkey_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_randkey_principal" ++ prog.globalEnv).lookup "kadm5_randkey_principal_3" = none)
    (hce0 : enumConst? prog.tags "kadm5_randkey_principal_3" = none)
    (hcp0 : prog.fnProtos "kadm5_randkey_principal_3" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.int .i32))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.int .i32))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.int .i32))] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kadm5_randkey_principal_3" (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.int .i32))] false (.typedef "kadm5_ret_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "kadm5_randkey_principal" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_randkey_principal (kadm5_randkey_principal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_setkey_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kadm5_setkey_principal_3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_setkey_principal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_setkey_principal.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_setkey_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_setkey_principal.retTy rv⌝

theorem kadm5_setkey_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kadm5_setkey_principal" ++ prog.globalEnv).lookup "kadm5_setkey_principal_3" = none)
    (hce0 : enumConst? prog.tags "kadm5_setkey_principal_3" = none)
    (hcp0 : prog.fnProtos "kadm5_setkey_principal_3" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.int .i32)] false (.typedef "kadm5_ret_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.int .i32)] false (.typedef "kadm5_ret_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.int .i32)] false (.typedef "kadm5_ret_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kadm5_setkey_principal_3" (PCMFnSpec.handed [(.ptr .void), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.int .u32), (.int .i32), (.ptr (.typedef "krb5_key_salt_tuple" (.structTy "__krb5_key_salt_tuple"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.int .i32)] false (.typedef "kadm5_ret_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "kadm5_setkey_principal" Krb5.LibKadm5Srv.SvrPrincipal.sourceTU_fn_kadm5_setkey_principal (kadm5_setkey_principal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Krb5.Proof.Inferred2.LibKadm5SrvSvrPrincipal

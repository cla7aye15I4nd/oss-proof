import Krb5.Code.src.lib.rpc.«auth_gssapi_misc.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/auth_gssapi_misc.c`: bodies that call functions

`gssrpc_auth_gssapi_display_status`, `gssrpc_xdr_authgssapi_creds`,
`gssrpc_xdr_authgssapi_init_arg`, `gssrpc_xdr_authgssapi_init_res`.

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

namespace Krb5.Proof.Inferred2.LibRpcAuthGssapiMisc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_auth_gssapi_display_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `auth_gssapi_display_status_1`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_auth_gssapi_display_status_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_auth_gssapi_display_status.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_auth_gssapi_display_status.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_auth_gssapi_display_status.retTy rv⌝

theorem gssrpc_auth_gssapi_display_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_auth_gssapi_display_status" ++ prog.globalEnv).lookup "auth_gssapi_display_status_1" = none)
    (hce0 : enumConst? prog.tags "auth_gssapi_display_status_1" = none)
    (hcp0 : prog.fnProtos "auth_gssapi_display_status_1" = some ((PCMFnSpec.handed [(.ptr (.int .i8)), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i8)), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i8)), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "auth_gssapi_display_status_1" (PCMFnSpec.handed [(.ptr (.int .i8)), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32), (.int .i32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "gssrpc_auth_gssapi_display_status" Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_auth_gssapi_display_status (gssrpc_auth_gssapi_display_status_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0, gc1⟩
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

/-- `gssrpc_xdr_authgssapi_creds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`, `gssrpc_xdr_bool`, `gssrpc_xdr_gss_buf`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_authgssapi_creds_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_creds.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_creds.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_creds.retTy rv⌝

theorem gssrpc_xdr_authgssapi_creds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_authgssapi_creds" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_authgssapi_creds" ++ prog.globalEnv).lookup "gssrpc_xdr_bool" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_bool" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_bool" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "bool_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "bool_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "bool_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_bool" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "bool_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "gssrpc_xdr_authgssapi_creds" ++ prog.globalEnv).lookup "gssrpc_xdr_gss_buf" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_gss_buf" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_gss_buf" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_gss_buf" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_auth_gssapi_creds") "version" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_auth_gssapi_creds") "auth_msg" = some (4, (.typedef "bool_t" (.int .i32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_auth_gssapi_creds") "client_handle" = some (8, (.typedef "gss_buffer_desc" (.structTy "gss_buffer_desc_struct")))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_authgssapi_creds" Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_creds (gssrpc_xdr_authgssapi_creds_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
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

/-- `gssrpc_xdr_authgssapi_init_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`, `gssrpc_xdr_gss_buf`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_authgssapi_init_arg_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_arg.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_arg.retTy rv⌝

theorem gssrpc_xdr_authgssapi_init_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_authgssapi_init_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_authgssapi_init_arg" ++ prog.globalEnv).lookup "gssrpc_xdr_gss_buf" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_gss_buf" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_gss_buf" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_gss_buf" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_arg") "version" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_arg") "token" = some (8, (.typedef "gss_buffer_desc" (.structTy "gss_buffer_desc_struct")))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_authgssapi_init_arg" Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_arg (gssrpc_xdr_authgssapi_init_arg_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `gssrpc_xdr_authgssapi_init_res`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`, `gssrpc_xdr_gss_buf`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_authgssapi_init_res_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_res.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_res.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G0 × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 24) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 28) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 48) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_res.retTy rv⌝

theorem gssrpc_xdr_authgssapi_init_res_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_authgssapi_init_res" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_authgssapi_init_res" ++ prog.globalEnv).lookup "gssrpc_xdr_gss_buf" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_gss_buf" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_gss_buf" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_gss_buf" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "version" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "client_handle" = some (8, (.typedef "gss_buffer_desc" (.structTy "gss_buffer_desc_struct"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "gss_major" = some (24, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "gss_minor" = some (28, (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "token" = some (32, (.typedef "gss_buffer_desc" (.structTy "gss_buffer_desc_struct"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_auth_gssapi_init_res") "signed_isn" = some (48, (.typedef "gss_buffer_desc" (.structTy "gss_buffer_desc_struct")))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_authgssapi_init_res" Krb5.LibRpc.AuthGssapiMisc.sourceTU_fn_gssrpc_xdr_authgssapi_init_res (gssrpc_xdr_authgssapi_init_res_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcAuthGssapiMisc

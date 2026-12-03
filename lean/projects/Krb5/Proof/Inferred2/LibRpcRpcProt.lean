import Krb5.Code.src.lib.rpc.«rpc_prot.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/rpc_prot.c`: bodies that call functions

`gssrpc_xdr_callhdr`, `gssrpc_xdr_des_block`, `gssrpc_xdr_opaque_auth`,
`gssrpc_xdr_rejected_reply`, `gssrpc_xdr_replymsg`, `xdr_accepted_reply_void`,
`xdr_rejected_reply_void`.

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

namespace Krb5.Proof.Inferred2.LibRpcRpcProt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_xdr_callhdr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`, `gssrpc_xdr_enum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_callhdr_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_callhdr.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_callhdr.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.enumTy "xdr_op" true) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 4) (.enumTy "msg_type" true) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8 + 0 + 0) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8 + 0 + 4) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8 + 0 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_callhdr.retTy rv⌝

theorem gssrpc_xdr_callhdr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_callhdr" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_callhdr" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "rpc_msg") "rm_direction" = some (4, (.enumTy "msg_type" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "rpc_msg") "ru" = some (8, (.anonUnion [("RM_cmb", (.structTy "call_body")), ("RM_rmb", (.structTy "reply_body"))])))
    (hfl2 : fieldLayout? prog.tags (.structTy "call_body") "cb_rpcvers" = some (0, (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hfl4 : fieldLayout? prog.tags (.structTy "rpc_msg") "rm_xid" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "call_body") "cb_prog" = some (4, (.typedef "rpcprog_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "call_body") "cb_vers" = some (8, (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hen0 : enumConst? prog.tags "CALL" = some 0)
    (hgl0 : (prog.fnStatics "gssrpc_xdr_callhdr" ++ prog.globalEnv).lookup "CALL" = none)
    (hen1 : enumConst? prog.tags "XDR_ENCODE" = some 0)
    (hgl1 : (prog.fnStatics "gssrpc_xdr_callhdr" ++ prog.globalEnv).lookup "XDR_ENCODE" = none) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_callhdr" Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_callhdr (gssrpc_xdr_callhdr_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v2, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `gssrpc_xdr_des_block`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_opaque`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_des_block_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_des_block.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_des_block.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.u64.signed = true then    (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "des_block" (CTy.unionTy "des_block")))).toInt   else (↑(BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "des_block" (CTy.unionTy "des_block")))).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_des_block.retTy rv⌝

theorem gssrpc_xdr_des_block_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_des_block" ++ prog.globalEnv).lookup "gssrpc_xdr_opaque" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_opaque" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_opaque" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_opaque" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_des_block" Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_des_block (gssrpc_xdr_des_block_inferred_spec prog.tags P0) := by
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

/-- `gssrpc_xdr_opaque_auth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_enum`, `gssrpc_xdr_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_opaque_auth_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_opaque_auth.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_opaque_auth.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 400).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 400).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_opaque_auth.retTy rv⌝

theorem gssrpc_xdr_opaque_auth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_opaque_auth" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_opaque_auth" ++ prog.globalEnv).lookup "gssrpc_xdr_bytes" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_bytes" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_bytes" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "opaque_auth") "oa_flavor" = some (0, (.typedef "enum_t" (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "opaque_auth") "oa_base" = some (8, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "opaque_auth") "oa_length" = some (16, (.typedef "u_int" (.typedef "__u_int" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_opaque_auth" Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_opaque_auth (gssrpc_xdr_opaque_auth_inferred_spec prog.tags P0 P1) := by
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

/-- `gssrpc_xdr_rejected_reply`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_enum`, `gssrpc_xdr_u_int32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_rejected_reply_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_rejected_reply.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_rejected_reply.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.enumTy "reject_stat" true) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    ((Int64.ofInt ((Int64.ofInt (↑(g.2.2.2.1 + 4) : Int)).toInt + (↑0 : Int))).toInt +     (↑(memberBit 0         (if           (CTy.typedef "rpcvers_t"               (CTy.typedef "uint32_t"                (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "rpcvers_t"             (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))         else          sizeofTy tags           (CTy.typedef "rpcvers_t" (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))         (max 1          (alignofTy tags           (CTy.typedef "rpcvers_t"            (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))))         (CTy.typedef "rpcvers_t"           (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth? /        8) :      Int)))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    ((Int64.ofInt ((Int64.ofInt (↑(g.2.2.2.1 + 4) : Int)).toInt + (↑0 : Int))).toInt +     (↑(memberBit         (memberBit 0           (if             (CTy.typedef "rpcvers_t"                 (CTy.typedef "uint32_t"                  (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth?.isSome =              true then            max 1             (alignofTy tags              (CTy.typedef "rpcvers_t"               (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))           else            sizeofTy tags             (CTy.typedef "rpcvers_t"              (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))           (max 1            (alignofTy tags             (CTy.typedef "rpcvers_t"              (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))))           (CTy.typedef "rpcvers_t"             (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth? +          (CTy.typedef "rpcvers_t"              (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth?.getD           (8 *            sizeofTy tags             (CTy.typedef "rpcvers_t"              (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))))         (if           (CTy.typedef "rpcvers_t"               (CTy.typedef "uint32_t"                (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "rpcvers_t"             (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))         else          sizeofTy tags           (CTy.typedef "rpcvers_t" (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))))         (max 1          (alignofTy tags           (CTy.typedef "rpcvers_t"            (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))))))         (CTy.typedef "rpcvers_t"           (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32)))).bitWidth? /        8) :      Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt ((Int64.ofInt (↑(g.2.2.2.1 + 4) : Int)).toInt + (↑0 : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_rejected_reply.retTy rv⌝

theorem gssrpc_xdr_rejected_reply_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_rejected_reply" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_rejected_reply" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "rejected_reply") "rj_stat" = some (0, (.enumTy "reject_stat" true)))
    (hfl1 : fieldLayout? prog.tags (.structTy "rejected_reply") "ru" = some (4, (.anonUnion [("RJ_versions", (.anonStruct [("low", (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("high", (.typedef "rpcvers_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))])), ("RJ_why", (.enumTy "auth_stat" true))]))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_rejected_reply" Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_rejected_reply (gssrpc_xdr_rejected_reply_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2, gc3⟩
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

/-- `gssrpc_xdr_replymsg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int32`, `gssrpc_xdr_enum`, `gssrpc_xdr_union`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_xdr_replymsg_inferred_spec (tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_replymsg.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_replymsg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.enumTy "msg_type" true) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8 + 0 + 0) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8 + 0 + 8) : Int)), Val.ptr b2 0, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_replymsg.retTy rv⌝

theorem gssrpc_xdr_replymsg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_xdr_replymsg" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int32" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int32" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int32" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int32" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "gssrpc_xdr_replymsg" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "gssrpc_xdr_replymsg" ++ prog.globalEnv).lookup "gssrpc_xdr_union" = none)
    (hce2 : enumConst? prog.tags "gssrpc_xdr_union" = none)
    (hcp2 : prog.fnProtos "gssrpc_xdr_union" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32))), (.ptr (.int .i8)), (.ptr (.structTy "xdr_discrim")), (.typedef "xdrproc_t" (.fnPtr (.typedef "bool_t" (.int .i32)) [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr .void)] false))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32))), (.ptr (.int .i8)), (.ptr (.structTy "xdr_discrim")), (.typedef "xdrproc_t" (.fnPtr (.typedef "bool_t" (.int .i32)) [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr .void)] false))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32))), (.ptr (.int .i8)), (.ptr (.structTy "xdr_discrim")), (.typedef "xdrproc_t" (.fnPtr (.typedef "bool_t" (.int .i32)) [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr .void)] false))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_union" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32))), (.ptr (.int .i8)), (.ptr (.structTy "xdr_discrim")), (.typedef "xdrproc_t" (.fnPtr (.typedef "bool_t" (.int .i32)) [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr .void)] false))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "rpc_msg") "rm_xid" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "rpc_msg") "rm_direction" = some (4, (.enumTy "msg_type" true)))
    (hfl2 : fieldLayout? prog.tags (.structTy "rpc_msg") "ru" = some (8, (.anonUnion [("RM_cmb", (.structTy "call_body")), ("RM_rmb", (.structTy "reply_body"))])))
    (hfl3 : fieldLayout? prog.tags (.structTy "reply_body") "rp_stat" = some (0, (.enumTy "reply_stat" true)))
    (hfl4 : fieldLayout? prog.tags (.structTy "reply_body") "ru" = some (8, (.anonUnion [("RP_ar", (.structTy "accepted_reply")), ("RP_dr", (.structTy "rejected_reply"))])))
    (hen0 : enumConst? prog.tags "REPLY" = some 1)
    (hgl0 : (prog.fnStatics "gssrpc_xdr_replymsg" ++ prog.globalEnv).lookup "REPLY" = none)
    (hgv2 : (prog.fnStatics "gssrpc_xdr_replymsg" ++ prog.globalEnv).lookup "reply_dscrm" = some (b2, (.array (.structTy "xdr_discrim") (some 3)))) :
    PCMBodyValid prog cfg ext n "gssrpc_xdr_replymsg" Krb5.LibRpc.RpcProt.sourceTU_fn_gssrpc_xdr_replymsg (gssrpc_xdr_replymsg_inferred_spec prog.tags b2 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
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

/-- `xdr_accepted_reply_void`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_accepted_reply`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_accepted_reply_void_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_accepted_reply_void.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_accepted_reply_void.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_accepted_reply_void.retTy rv⌝

theorem xdr_accepted_reply_void_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_accepted_reply_void" ++ prog.globalEnv).lookup "gssrpc_xdr_accepted_reply" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_accepted_reply" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_accepted_reply" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "accepted_reply"))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "accepted_reply"))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "accepted_reply"))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_accepted_reply" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "accepted_reply"))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_accepted_reply_void" Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_accepted_reply_void (xdr_accepted_reply_void_inferred_spec prog.tags P0) := by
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

/-- `xdr_rejected_reply_void`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_rejected_reply`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_rejected_reply_void_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_rejected_reply_void.params.map (·.ty)
  retTy := Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_rejected_reply_void.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_rejected_reply_void.retTy rv⌝

theorem xdr_rejected_reply_void_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_rejected_reply_void" ++ prog.globalEnv).lookup "gssrpc_xdr_rejected_reply" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_rejected_reply" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_rejected_reply" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rejected_reply"))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rejected_reply"))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rejected_reply"))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_rejected_reply" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rejected_reply"))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_rejected_reply_void" Krb5.LibRpc.RpcProt.sourceTU_fn_xdr_rejected_reply_void (xdr_rejected_reply_void_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibRpcRpcProt

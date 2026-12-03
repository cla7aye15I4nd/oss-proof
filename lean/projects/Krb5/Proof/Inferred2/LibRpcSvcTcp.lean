import Krb5.Code.src.lib.rpc.«svc_tcp.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/rpc/svc_tcp.c`: bodies that call functions

`abortx`, `abortx_freeargs`, `abortx_getargs`, `abortx_reply`, `gssrpc_svcfd_create`,
`svctcp_recv`, `svctcp_stat`.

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

namespace Krb5.Proof.Inferred2.LibRpcSvcTcp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `abortx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `abort`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def abortx_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx.retTy rv⌝

theorem abortx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "abortx" ++ prog.globalEnv).lookup "abort" = none)
    (hce0 : enumConst? prog.tags "abort" = none)
    (hcp0 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P0).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P0)) :
    PCMBodyValid prog cfg ext n "abortx" Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx (abortx_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `abortx_freeargs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `abortx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def abortx_freeargs_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_freeargs.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_freeargs.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_freeargs.retTy rv⌝

theorem abortx_freeargs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "abortx_freeargs" ++ prog.globalEnv).lookup "abortx" = none)
    (hce0 : enumConst? prog.tags "abortx" = none)
    (hcp0 : prog.fnProtos "abortx" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abortx" (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "abortx_freeargs" Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_freeargs (abortx_freeargs_inferred_spec prog.tags P0) := by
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
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `abortx_getargs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `abortx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def abortx_getargs_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_getargs.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_getargs.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_getargs.retTy rv⌝

theorem abortx_getargs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "abortx_getargs" ++ prog.globalEnv).lookup "abortx" = none)
    (hce0 : enumConst? prog.tags "abortx" = none)
    (hcp0 : prog.fnProtos "abortx" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abortx" (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "abortx_getargs" Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_getargs (abortx_getargs_inferred_spec prog.tags P0) := by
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
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `abortx_reply`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `abortx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def abortx_reply_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_reply.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_reply.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_reply.retTy rv⌝

theorem abortx_reply_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "abortx_reply" ++ prog.globalEnv).lookup "abortx" = none)
    (hce0 : enumConst? prog.tags "abortx" = none)
    (hcp0 : prog.fnProtos "abortx" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abortx" (PCMFnSpec.handed ([] : List CTy) false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "abortx_reply" Krb5.LibRpc.SvcTcp.sourceTU_fn_abortx_reply (abortx_reply_inferred_spec prog.tags P0) := by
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

/-- `gssrpc_svcfd_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `makefd_xprt`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_svcfd_create_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_gssrpc_svcfd_create.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_gssrpc_svcfd_create.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u32 g.2.1, .int .u32 g.2.2.1]⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.i32 g.1, Val.int IntKind.u32 g.2.1, Val.int IntKind.u32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_gssrpc_svcfd_create.retTy rv⌝

theorem gssrpc_svcfd_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssrpc_svcfd_create" ++ prog.globalEnv).lookup "makefd_xprt" = none)
    (hce0 : enumConst? prog.tags "makefd_xprt" = none)
    (hcp0 : prog.fnProtos "makefd_xprt" = some ((PCMFnSpec.handed [(.int .i32), (.typedef "u_int" (.typedef "__u_int" (.int .u32))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.typedef "u_int" (.typedef "__u_int" (.int .u32))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.typedef "u_int" (.typedef "__u_int" (.int .u32))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "makefd_xprt" (PCMFnSpec.handed [(.int .i32), (.typedef "u_int" (.typedef "__u_int" (.int .u32))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) P0)) :
    PCMBodyValid prog cfg ext n "gssrpc_svcfd_create" Krb5.LibRpc.SvcTcp.sourceTU_fn_gssrpc_svcfd_create (gssrpc_svcfd_create_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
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

/-- `svctcp_recv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdrrec_skiprecord`, `gssrpc_xdr_callmsg`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def svctcp_recv_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_recv.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_recv.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.enumTy "xdr_op" true) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_recv.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) (.enumTy "xdr_op" true)

theorem svctcp_recv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "svctcp_recv" ++ prog.globalEnv).lookup "gssrpc_xdrrec_skiprecord" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdrrec_skiprecord" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdrrec_skiprecord" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdrrec_skiprecord" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "svctcp_recv" ++ prog.globalEnv).lookup "gssrpc_xdr_callmsg" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_callmsg" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_callmsg" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rpc_msg"))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rpc_msg"))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rpc_msg"))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_callmsg" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.structTy "rpc_msg"))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "SVCXPRT") "xp_p1" = some (72, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "tcp_conn") "xdrs" = some (8, (.typedef "XDR" (.structTy "XDR"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "XDR") "x_op" = some (0, (.enumTy "xdr_op" true)))
    (hfl3 : fieldLayout? prog.tags (.structTy "tcp_conn") "x_id" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "rpc_msg") "rm_xid" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hen0 : enumConst? prog.tags "XDR_DECODE" = some 1)
    (hgl0 : (prog.fnStatics "svctcp_recv" ++ prog.globalEnv).lookup "XDR_DECODE" = none) :
    PCMBodyValid prog cfg ext n "svctcp_recv" Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_recv (svctcp_recv_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, gc0, gc1⟩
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

/-- `svctcp_stat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdrrec_eof`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def svctcp_stat_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_stat.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_stat.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.enumTy "xprt_stat" true) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_stat.retTy rv⌝

theorem svctcp_stat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "svctcp_stat" ++ prog.globalEnv).lookup "gssrpc_xdrrec_eof" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdrrec_eof" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdrrec_eof" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdrrec_eof" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR")))] false (.typedef "bool_t" (.int .i32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "SVCXPRT") "xp_p1" = some (72, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "tcp_conn") "strm_stat" = some (0, (.enumTy "xprt_stat" true)))
    (hfl2 : fieldLayout? prog.tags (.structTy "tcp_conn") "xdrs" = some (8, (.typedef "XDR" (.structTy "XDR"))))
    (hen0 : enumConst? prog.tags "XPRT_DIED" = some 0)
    (hgl0 : (prog.fnStatics "svctcp_stat" ++ prog.globalEnv).lookup "XPRT_DIED" = none)
    (hen1 : enumConst? prog.tags "XPRT_MOREREQS" = some 1)
    (hgl1 : (prog.fnStatics "svctcp_stat" ++ prog.globalEnv).lookup "XPRT_MOREREQS" = none)
    (hen2 : enumConst? prog.tags "XPRT_IDLE" = some 2)
    (hgl2 : (prog.fnStatics "svctcp_stat" ++ prog.globalEnv).lookup "XPRT_IDLE" = none) :
    PCMBodyValid prog cfg ext n "svctcp_stat" Krb5.LibRpc.SvcTcp.sourceTU_fn_svctcp_stat (svctcp_stat_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcSvcTcp

import Krb5.Code.src.lib.rpc.«svc_auth_gssapi.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/svc_auth_gssapi.c`: bodies proved under an inferred footprint

`client_expire`, `gssrpc_svcauth_gssapi_set_log_badauth2_func`,
`gssrpc_svcauth_gssapi_set_log_badauth_func`, `gssrpc_svcauth_gssapi_set_log_badverf_func`,
`gssrpc_svcauth_gssapi_set_log_miscerr_func`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcSvcAuthGssapi

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `client_expire`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def client_expire_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_client_expire.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_client_expire.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_client_expire.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem client_expire_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_svc_auth_gssapi_data") "expiration" = some (40, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "client_expire" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_client_expire (client_expire_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_svcauth_gssapi_set_log_badauth2_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_svcauth_gssapi_set_log_badauth2_func_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth2_func.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth2_func.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badauth2_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth2_func.retTy rv⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badauth2_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))

theorem gssrpc_svcauth_gssapi_set_log_badauth2_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hgv2 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badauth2_func" ++ prog.globalEnv).lookup "log_badauth2" = some (b2, (.typedef "auth_gssapi_log_badauth2_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false))))
    (hgv3 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badauth2_func" ++ prog.globalEnv).lookup "log_badauth2_data" = some (b3, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_svcauth_gssapi_set_log_badauth2_func" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth2_func (gssrpc_svcauth_gssapi_set_log_badauth2_func_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_svcauth_gssapi_set_log_badauth_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_svcauth_gssapi_set_log_badauth_func_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth_func.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth_func.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badauth_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.structTy "sockaddr_in")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth_func.retTy rv⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badauth_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.structTy "sockaddr_in")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))

theorem gssrpc_svcauth_gssapi_set_log_badauth_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hgv2 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badauth_func" ++ prog.globalEnv).lookup "log_badauth" = some (b2, (.typedef "auth_gssapi_log_badauth_func" (.fnPtr .void [(.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.structTy "sockaddr_in")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false))))
    (hgv3 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badauth_func" ++ prog.globalEnv).lookup "log_badauth_data" = some (b3, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_svcauth_gssapi_set_log_badauth_func" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badauth_func (gssrpc_svcauth_gssapi_set_log_badauth_func_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_svcauth_gssapi_set_log_badverf_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_svcauth_gssapi_set_log_badverf_func_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badverf_func.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badverf_func.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badverf_func" (.fnPtr .void [(.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badverf_func.retTy rv⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_badverf_func" (.fnPtr .void [(.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))

theorem gssrpc_svcauth_gssapi_set_log_badverf_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hgv2 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badverf_func" ++ prog.globalEnv).lookup "log_badverf" = some (b2, (.typedef "auth_gssapi_log_badverf_func" (.fnPtr .void [(.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false))))
    (hgv3 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_badverf_func" ++ prog.globalEnv).lookup "log_badverf_data" = some (b3, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_svcauth_gssapi_set_log_badverf_func" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_badverf_func (gssrpc_svcauth_gssapi_set_log_badverf_func_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_svcauth_gssapi_set_log_miscerr_func`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc_svcauth_gssapi_set_log_miscerr_func_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_miscerr_func.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_miscerr_func.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_miscerr_func" (.fnPtr .void [(.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.ptr (.int .i8)), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_miscerr_func.retTy rv⌝ ∗
    PointsToAny tags b2 0 (.typedef "auth_gssapi_log_miscerr_func" (.fnPtr .void [(.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.ptr (.int .i8)), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false)) ∗
    PointsToAny tags b3 0 (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))

theorem gssrpc_svcauth_gssapi_set_log_miscerr_func_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId}
    (hgv2 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_miscerr_func" ++ prog.globalEnv).lookup "log_miscerr" = some (b2, (.typedef "auth_gssapi_log_miscerr_func" (.fnPtr .void [(.ptr (.structTy "svc_req")), (.ptr (.structTy "rpc_msg")), (.ptr (.int .i8)), (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8))))] false))))
    (hgv3 : (prog.fnStatics "gssrpc_svcauth_gssapi_set_log_miscerr_func" ++ prog.globalEnv).lookup "log_miscerr_data" = some (b3, (.typedef "caddr_t" (.typedef "__caddr_t" (.ptr (.int .i8)))))) :
    PCMBodyValid prog cfg ext n "gssrpc_svcauth_gssapi_set_log_miscerr_func" Krb5.LibRpc.SvcAuthGssapi.sourceTU_fn_gssrpc_svcauth_gssapi_set_log_miscerr_func (gssrpc_svcauth_gssapi_set_log_miscerr_func_inferred_spec prog.tags b2 b3) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcSvcAuthGssapi

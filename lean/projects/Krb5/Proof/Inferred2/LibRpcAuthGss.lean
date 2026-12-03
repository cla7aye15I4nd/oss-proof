import Krb5.Code.src.lib.rpc.«auth_gss.c»
import Krb5.Proof.Inferred.LibRpcAuthgssProt
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/auth_gss.c`: bodies that call functions

`authgss_nextverf`, `gssrpc_authgss_service`.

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

namespace Krb5.Proof.Inferred2.LibRpcAuthGss

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `authgss_nextverf`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `gssrpc_log_debug`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def authgss_nextverf_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGss.sourceTU_fn_authgss_nextverf.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGss.sourceTU_fn_authgss_nextverf.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGss.sourceTU_fn_authgss_nextverf.retTy rv⌝

theorem authgss_nextverf_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "authgss_nextverf" ++ prog.globalEnv).lookup "gssrpc_log_debug" = none)
    (hce0 : enumConst? prog.tags "gssrpc_log_debug" = none)
    (hcp0 : prog.fnProtos "gssrpc_log_debug" = some ((Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_log_debug" (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "authgss_nextverf" Krb5.LibRpc.AuthGss.sourceTU_fn_authgss_nextverf (authgss_nextverf_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc_authgss_service`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `gssrpc_log_debug`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssrpc_authgss_service_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.AuthGss.sourceTU_fn_gssrpc_authgss_service.params.map (·.ty)
  retTy := Krb5.LibRpc.AuthGss.sourceTU_fn_gssrpc_authgss_service.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.2.1 + 92 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.typedef "bool_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 52) (.typedef "rpc_gss_svc_t" (.int .u32)) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 92) (.typedef "rpc_gss_svc_t" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.AuthGss.sourceTU_fn_gssrpc_authgss_service.retTy rv⌝

theorem gssrpc_authgss_service_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "gssrpc_authgss_service" ++ prog.globalEnv).lookup "gssrpc_log_debug" = none)
    (hce0 : enumConst? prog.tags "gssrpc_log_debug" = none)
    (hcp0 : prog.fnProtos "gssrpc_log_debug" = some ((Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_log_debug" (Krb5.Proof.Inferred.LibRpcAuthgssProt.gssrpc_log_debug_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "AUTH") "ah_private" = some (64, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "rpc_gss_data") "established" = some (0, (.typedef "bool_t" (.int .i32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "rpc_gss_data") "sec" = some (40, (.structTy "rpc_gss_sec")))
    (hfl3 : fieldLayout? prog.tags (.structTy "rpc_gss_sec") "svc" = some (12, (.typedef "rpc_gss_svc_t" (.int .u32))))
    (hfl4 : fieldLayout? prog.tags (.structTy "rpc_gss_data") "gc" = some (80, (.structTy "rpc_gss_cred")))
    (hfl5 : fieldLayout? prog.tags (.structTy "rpc_gss_cred") "gc_svc" = some (12, (.typedef "rpc_gss_svc_t" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "gssrpc_authgss_service" Krb5.LibRpc.AuthGss.sourceTU_fn_gssrpc_authgss_service (gssrpc_authgss_service_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibRpcAuthGss

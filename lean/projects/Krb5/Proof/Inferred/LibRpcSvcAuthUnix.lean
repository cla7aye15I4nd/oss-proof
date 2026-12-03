import Krb5.Code.src.lib.rpc.«svc_auth_unix.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/svc_auth_unix.c`: bodies proved under an inferred footprint

`gssrpc__svcauth_short`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcSvcAuthUnix

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssrpc__svcauth_short`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssrpc__svcauth_short_inferred_spec (tags : TypeEnv) (_b4 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcAuthUnix.sourceTU_fn_gssrpc__svcauth_short.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcAuthUnix.sourceTU_fn_gssrpc__svcauth_short.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2 (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 64) (.ptr (.typedef "SVCAUTH" (.structTy "SVCAUTH")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibRpc.SvcAuthUnix.sourceTU_fn_gssrpc__svcauth_short.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2 (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 64) (.ptr (.typedef "SVCAUTH" (.structTy "SVCAUTH")))

theorem gssrpc__svcauth_short_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "svc_req") "rq_xprt" = some (64, (.ptr (.typedef "SVCXPRT" (.structTy "SVCXPRT")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "SVCXPRT") "xp_auth" = some (64, (.ptr (.typedef "SVCAUTH" (.structTy "SVCAUTH")))))
    (hen0 : enumConst? prog.tags "AUTH_REJECTEDCRED" = some 2)
    (hgl0 : (prog.fnStatics "gssrpc__svcauth_short" ++ prog.globalEnv).lookup "AUTH_REJECTEDCRED" = none)
    (hgv4 : (prog.fnStatics "gssrpc__svcauth_short" ++ prog.globalEnv).lookup "gssrpc_svc_auth_none" = some (b4, (.typedef "SVCAUTH" (.structTy "SVCAUTH")))) :
    PCMBodyValid prog cfg ext n "gssrpc__svcauth_short" Krb5.LibRpc.SvcAuthUnix.sourceTU_fn_gssrpc__svcauth_short (gssrpc__svcauth_short_inferred_spec prog.tags b4) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcSvcAuthUnix

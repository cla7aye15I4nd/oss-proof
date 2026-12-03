import OpenSSL.Code.ssl.«d1_lib.c»
import OpenSSL.Proof.Inferred.CryptoStackStack
import OpenSSL.Proof.Inferred.SslStatemStatem
import SepLogic.PCM.AutoSegment

/-!
# `ssl/d1_lib.c`: bodies that call functions

`dtls_listener_conn_needs_retry`, `sk_SSL_num`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.SslD1Lib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_listener_conn_needs_retry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_statem_in_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_listener_conn_needs_retry_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_needs_retry.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_needs_retry.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2336 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2336) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_needs_retry.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.typedef "MSG_FLOW_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 172) g.2.2.1 (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2336) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2)

theorem dtls_listener_conn_needs_retry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dtls_listener_conn_needs_retry" ++ prog.globalEnv).lookup "ossl_statem_in_error" = none)
    (hce0 : enumConst? prog.tags "ossl_statem_in_error" = none)
    (hcp0 : prog.fnProtos "ossl_statem_in_error" = some ((OpenSSL.Proof.Inferred.SslStatemStatem.ossl_statem_in_error_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslStatemStatem.ossl_statem_in_error_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslStatemStatem.ossl_statem_in_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_statem_in_error" (OpenSSL.Proof.Inferred.SslStatemStatem.ossl_statem_in_error_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "hello_retry_request" = some (2336, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "statem" = some (152, (.typedef "OSSL_STATEM" (.structTy "ossl_statem_st"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_statem_st") "hand_state" = some (20, (.typedef "OSSL_HANDSHAKE_STATE" (.int .u32))))
    (hen0 : enumConst? prog.tags "SSL_HRR_PENDING" = some 1)
    (hgl0 : (prog.fnStatics "dtls_listener_conn_needs_retry" ++ prog.globalEnv).lookup "SSL_HRR_PENDING" = none)
    (hen1 : enumConst? prog.tags "DTLS_ST_SW_HELLO_VERIFY_REQUEST" = some 23)
    (hgl1 : (prog.fnStatics "dtls_listener_conn_needs_retry" ++ prog.globalEnv).lookup "DTLS_ST_SW_HELLO_VERIFY_REQUEST" = none) :
    PCMBodyValid prog cfg ext n "dtls_listener_conn_needs_retry" OpenSSL.Ssl.D1Lib.sourceTU_fn_dtls_listener_conn_needs_retry (dtls_listener_conn_needs_retry_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v3, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sk_SSL_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_num`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_SSL_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Lib.sourceTU_fn_sk_SSL_num.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Lib.sourceTU_fn_sk_SSL_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Lib.sourceTU_fn_sk_SSL_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem sk_SSL_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_SSL_num" ++ prog.globalEnv).lookup "OPENSSL_sk_num" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_num" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_num" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_num" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_SSL_num" OpenSSL.Ssl.D1Lib.sourceTU_fn_sk_SSL_num (sk_SSL_num_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslD1Lib

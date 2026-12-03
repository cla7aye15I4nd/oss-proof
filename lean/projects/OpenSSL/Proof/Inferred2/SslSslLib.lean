import OpenSSL.Code.ssl.«ssl_lib.c»
import OpenSSL.Proof.Inferred.CryptoBioBssDgram
import OpenSSL.Proof.Inferred.CryptoBioBssSock
import OpenSSL.Proof.Inferred.CryptoLhashLhash
import OpenSSL.Proof.Inferred.CryptoStackStack
import OpenSSL.Proof.Inferred.SslQuicQuicMethod
import OpenSSL.Proof.Inferred.SslSslLib
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_lib.c`: bodies that call functions

`SSL_CTX_is_quic`, `SSL_CTX_set_block_padding_ex`, `fd_method`, `lh_SSL_SESSION_num_items`,
`sk_X509_HS_CACHE_ENT_num`, `ssl_cipher_id_cmp_BSEARCH_CMP_FN`.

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

namespace OpenSSL.Proof.Inferred2.SslSslLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_is_quic`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OSSL_QUIC_client_method`, `OSSL_QUIC_client_thread_method`, `OSSL_QUIC_server_method`, `OSSL_QUIC_method`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_is_quic_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_is_quic.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_is_quic.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_is_quic.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2

theorem SSL_CTX_is_quic_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId} {cb1_0 : BlockId} {cb2_0 : BlockId} {cb3_0 : BlockId}
    (hcl0 : (prog.fnStatics "SSL_CTX_is_quic" ++ prog.globalEnv).lookup "OSSL_QUIC_client_method" = none)
    (hce0 : enumConst? prog.tags "OSSL_QUIC_client_method" = none)
    (hcp0 : prog.fnProtos "OSSL_QUIC_client_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_client_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0))
    (hcl1 : (prog.fnStatics "SSL_CTX_is_quic" ++ prog.globalEnv).lookup "OSSL_QUIC_client_thread_method" = none)
    (hce1 : enumConst? prog.tags "OSSL_QUIC_client_thread_method" = none)
    (hcp1 : prog.fnProtos "OSSL_QUIC_client_thread_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_client_thread_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0))
    (hcl2 : (prog.fnStatics "SSL_CTX_is_quic" ++ prog.globalEnv).lookup "OSSL_QUIC_server_method" = none)
    (hce2 : enumConst? prog.tags "OSSL_QUIC_server_method" = none)
    (hcp2 : prog.fnProtos "OSSL_QUIC_server_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_server_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0))
    (hcl3 : (prog.fnStatics "SSL_CTX_is_quic" ++ prog.globalEnv).lookup "OSSL_QUIC_method" = none)
    (hce3 : enumConst? prog.tags "OSSL_QUIC_method" = none)
    (hcp3 : prog.fnProtos "OSSL_QUIC_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "method" = some (8, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_is_quic" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_is_quic (SSL_CTX_is_quic_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CTX_set_block_padding_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OSSL_QUIC_client_method`, `OSSL_QUIC_client_thread_method`, `OSSL_QUIC_server_method`, `OSSL_QUIC_method`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CTX_set_block_padding_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_block_padding_ex.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_block_padding_ex.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 1096 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2.2.2 ∗
    PointsToAny tags g.1 (g.2.1 + 1088) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 1096) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_block_padding_ex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) g.2.2.2.2.2 ∗
    PointsToAny tags g.1 (g.2.1 + 1088) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 1096) (.typedef "size_t" (.int .u64))

theorem SSL_CTX_set_block_padding_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId} {cb1_0 : BlockId} {cb2_0 : BlockId} {cb3_0 : BlockId}
    (hcl0 : (prog.fnStatics "SSL_CTX_set_block_padding_ex" ++ prog.globalEnv).lookup "OSSL_QUIC_client_method" = none)
    (hce0 : enumConst? prog.tags "OSSL_QUIC_client_method" = none)
    (hcp0 : prog.fnProtos "OSSL_QUIC_client_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_client_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_method_inferred_spec prog.tags cb0_0))
    (hcl1 : (prog.fnStatics "SSL_CTX_set_block_padding_ex" ++ prog.globalEnv).lookup "OSSL_QUIC_client_thread_method" = none)
    (hce1 : enumConst? prog.tags "OSSL_QUIC_client_thread_method" = none)
    (hcp1 : prog.fnProtos "OSSL_QUIC_client_thread_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_client_thread_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_client_thread_method_inferred_spec prog.tags cb1_0))
    (hcl2 : (prog.fnStatics "SSL_CTX_set_block_padding_ex" ++ prog.globalEnv).lookup "OSSL_QUIC_server_method" = none)
    (hce2 : enumConst? prog.tags "OSSL_QUIC_server_method" = none)
    (hcp2 : prog.fnProtos "OSSL_QUIC_server_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_server_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_server_method_inferred_spec prog.tags cb2_0))
    (hcl3 : (prog.fnStatics "SSL_CTX_set_block_padding_ex" ++ prog.globalEnv).lookup "OSSL_QUIC_method" = none)
    (hce3 : enumConst? prog.tags "OSSL_QUIC_method" = none)
    (hcp3 : prog.fnProtos "OSSL_QUIC_method" = some ((OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "OSSL_QUIC_method" (OpenSSL.Proof.Inferred.SslQuicQuicMethod.OSSL_QUIC_method_inferred_spec prog.tags cb3_0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "method" = some (8, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "block_padding" = some (1088, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "hs_padding" = some (1096, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SSL_CTX_set_block_padding_ex" OpenSSL.Ssl.SslLib.sourceTU_fn_SSL_CTX_set_block_padding_ex (SSL_CTX_set_block_padding_ex_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fd_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BIO_s_datagram`, `BIO_s_socket`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fd_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_fd_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_fd_method.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_fd_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem fd_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {cb0_0 : BlockId} {cb1_0 : BlockId}
    (hcl0 : (prog.fnStatics "fd_method" ++ prog.globalEnv).lookup "BIO_s_datagram" = none)
    (hce0 : enumConst? prog.tags "BIO_s_datagram" = none)
    (hcp0 : prog.fnProtos "BIO_s_datagram" = some ((OpenSSL.Proof.Inferred.CryptoBioBssDgram.BIO_s_datagram_inferred_spec prog.tags cb0_0).retTy, (OpenSSL.Proof.Inferred.CryptoBioBssDgram.BIO_s_datagram_inferred_spec prog.tags cb0_0).paramTys, (OpenSSL.Proof.Inferred.CryptoBioBssDgram.BIO_s_datagram_inferred_spec prog.tags cb0_0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BIO_s_datagram" (OpenSSL.Proof.Inferred.CryptoBioBssDgram.BIO_s_datagram_inferred_spec prog.tags cb0_0))
    (hcl1 : (prog.fnStatics "fd_method" ++ prog.globalEnv).lookup "BIO_s_socket" = none)
    (hce1 : enumConst? prog.tags "BIO_s_socket" = none)
    (hcp1 : prog.fnProtos "BIO_s_socket" = some ((OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_s_socket_inferred_spec prog.tags cb1_0).retTy, (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_s_socket_inferred_spec prog.tags cb1_0).paramTys, (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_s_socket_inferred_spec prog.tags cb1_0).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BIO_s_socket" (OpenSSL.Proof.Inferred.CryptoBioBssSock.BIO_s_socket_inferred_spec prog.tags cb1_0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "fd_method" OpenSSL.Ssl.SslLib.sourceTU_fn_fd_method (fd_method_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `lh_SSL_SESSION_num_items`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_num_items`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_SSL_SESSION_num_items_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_lh_SSL_SESSION_num_items.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_lh_SSL_SESSION_num_items.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_lh_SSL_SESSION_num_items.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem lh_SSL_SESSION_num_items_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_SSL_SESSION_num_items" ++ prog.globalEnv).lookup "OPENSSL_LH_num_items" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_num_items" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_num_items" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_num_items" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_SSL_SESSION_num_items" OpenSSL.Ssl.SslLib.sourceTU_fn_lh_SSL_SESSION_num_items (lh_SSL_SESSION_num_items_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sk_X509_HS_CACHE_ENT_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_num`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_X509_HS_CACHE_ENT_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_sk_X509_HS_CACHE_ENT_num.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_sk_X509_HS_CACHE_ENT_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_sk_X509_HS_CACHE_ENT_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem sk_X509_HS_CACHE_ENT_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_X509_HS_CACHE_ENT_num" ++ prog.globalEnv).lookup "OPENSSL_sk_num" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_num" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_num" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_num" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_num_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_X509_HS_CACHE_ENT_num" OpenSSL.Ssl.SslLib.sourceTU_fn_sk_X509_HS_CACHE_ENT_num (sk_X509_HS_CACHE_ENT_num_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_cipher_id_cmp_BSEARCH_CMP_FN`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ssl_cipher_id_cmp`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_cipher_id_cmp_BSEARCH_CMP_FN_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp_BSEARCH_CMP_FN.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp_BSEARCH_CMP_FN.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp_BSEARCH_CMP_FN.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)

theorem ssl_cipher_id_cmp_BSEARCH_CMP_FN_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ssl_cipher_id_cmp_BSEARCH_CMP_FN" ++ prog.globalEnv).lookup "ssl_cipher_id_cmp" = none)
    (hce0 : enumConst? prog.tags "ssl_cipher_id_cmp" = none)
    (hcp0 : prog.fnProtos "ssl_cipher_id_cmp" = some ((OpenSSL.Proof.Inferred.SslSslLib.ssl_cipher_id_cmp_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslSslLib.ssl_cipher_id_cmp_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslSslLib.ssl_cipher_id_cmp_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssl_cipher_id_cmp" (OpenSSL.Proof.Inferred.SslSslLib.ssl_cipher_id_cmp_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ssl_cipher_id_cmp_BSEARCH_CMP_FN" OpenSSL.Ssl.SslLib.sourceTU_fn_ssl_cipher_id_cmp_BSEARCH_CMP_FN (ssl_cipher_id_cmp_BSEARCH_CMP_FN_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslSslLib

import OpenSSL.Code.ssl.quic.«quic_impl.c»
import OpenSSL.Proof.Inferred.CryptoLhashLhash
import OpenSSL.Proof.Inferred.SslQuicQuicChannel
import OpenSSL.Proof.Inferred.SslQuicQuicImpl
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_impl.c`: bodies that call functions

`lh_QUIC_TOKEN_error`, `lh_QUIC_TOKEN_get_down_load`, `lh_QUIC_TOKEN_num_items`,
`lh_QUIC_TOKEN_set_down_load`, `ossl_quic_stream_is_local_init`, `quic_raise_normal_error`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicImpl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `lh_QUIC_TOKEN_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_TOKEN_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem lh_QUIC_TOKEN_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_TOKEN_error" ++ prog.globalEnv).lookup "OPENSSL_LH_error" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_error" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_error" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_error" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_error_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_TOKEN_error" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_error (lh_QUIC_TOKEN_error_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_TOKEN_get_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_get_down_load`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_TOKEN_get_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_get_down_load.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_get_down_load.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_get_down_load.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem lh_QUIC_TOKEN_get_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_TOKEN_get_down_load" ++ prog.globalEnv).lookup "OPENSSL_LH_get_down_load" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_get_down_load" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_get_down_load" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_get_down_load" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_get_down_load_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_TOKEN_get_down_load" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_get_down_load (lh_QUIC_TOKEN_get_down_load_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_TOKEN_num_items`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_num_items`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_TOKEN_num_items_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_num_items.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_num_items.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_num_items.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem lh_QUIC_TOKEN_num_items_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_TOKEN_num_items" ++ prog.globalEnv).lookup "OPENSSL_LH_num_items" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_num_items" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_num_items" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_num_items" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_num_items_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_TOKEN_num_items" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_num_items (lh_QUIC_TOKEN_num_items_inferred_spec prog.tags) := by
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

/-- `lh_QUIC_TOKEN_set_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_LH_set_down_load`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def lh_QUIC_TOKEN_set_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_set_down_load.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_set_down_load.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_set_down_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)

theorem lh_QUIC_TOKEN_set_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "lh_QUIC_TOKEN_set_down_load" ++ prog.globalEnv).lookup "OPENSSL_LH_set_down_load" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_LH_set_down_load" = none)
    (hcp0 : prog.fnProtos "OPENSSL_LH_set_down_load" = some ((OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_LH_set_down_load" (OpenSSL.Proof.Inferred.CryptoLhashLhash.OPENSSL_LH_set_down_load_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "lh_QUIC_TOKEN_set_down_load" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_lh_QUIC_TOKEN_set_down_load (lh_QUIC_TOKEN_set_down_load_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ossl_quic_stream_is_local_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_stream_is_server_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_is_local_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_is_local_init.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_is_local_init.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 259 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 259) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_is_local_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 259) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem ossl_quic_stream_is_local_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_stream_is_local_init" ++ prog.globalEnv).lookup "ossl_quic_stream_is_server_init" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_stream_is_server_init" = none)
    (hcp0 : prog.fnProtos "ossl_quic_stream_is_server_init" = some ((OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_stream_is_server_init" (OpenSSL.Proof.Inferred.SslQuicQuicChannel.ossl_quic_stream_is_server_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "as_server" = some (259, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_is_local_init" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_is_local_init (ossl_quic_stream_is_local_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `quic_raise_normal_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `quic_set_last_error`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def quic_raise_normal_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_raise_normal_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_raise_normal_error.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 52 < ptrDiffLimit ∧ g.2.2.2.2.1 + 376 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_CONNECTION" (.structTy "quic_conn_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st"))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 376) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 184) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_raise_normal_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_CONNECTION" (.structTy "quic_conn_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st"))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 376) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 184) (.int .i32)

theorem quic_raise_normal_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "quic_raise_normal_error" ++ prog.globalEnv).lookup "quic_set_last_error" = none)
    (hce0 : enumConst? prog.tags "quic_set_last_error" = none)
    (hcp0 : prog.fnProtos "quic_set_last_error" = some ((OpenSSL.Proof.Inferred.SslQuicQuicImpl.quic_set_last_error_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.quic_set_last_error_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicImpl.quic_set_last_error_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "quic_set_last_error" (OpenSSL.Proof.Inferred.SslQuicQuicImpl.quic_set_last_error_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "quic_raise_normal_error" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_raise_normal_error (quic_raise_normal_error_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicImpl

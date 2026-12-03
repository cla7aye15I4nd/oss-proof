import OpenSSL.Code.ssl.quic.«quic_impl.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_impl.c`: bodies proved under an inferred footprint

`aon_write_begin`, `aon_write_finish`, `error_to_want`, `need_notifier_for_domain_flags`,
`ossl_quic_deinit`, `ossl_quic_get_cipher`, `ossl_quic_get_key_update_type`,
`ossl_quic_num_ciphers`, `ossl_quic_obj_get0_engine`, `ossl_quic_obj_get0_port`,
`ossl_quic_obj_set_domain_flags`, `ossl_quic_renegotiate_check`, `ossl_quic_stream_has_recv`,
`ossl_quic_stream_has_recv_buffer`, `ossl_quic_stream_has_send`,
`ossl_quic_stream_has_send_buffer`, `ossl_quic_stream_recv_is_reset`,
`ossl_quic_stream_send_is_reset`, `ossl_rio_notifier_as_fd`,
`qc_get_effective_incoming_stream_policy`, `qctx_is_top_level`, `quic_set_last_error`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicImpl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aon_write_begin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aon_write_begin_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_begin.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_begin.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 136) (.int .u8) (.int .u8 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_begin.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64))

theorem aon_write_begin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_write_in_progress" = some (136, (.bitField (.int .u32) 1 2)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_base" = some (144, (.ptr (.const_ (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_pos" = some (160, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_len" = some (152, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "aon_write_begin" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_begin (aon_write_begin_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aon_write_finish`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aon_write_finish_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_finish.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_finish.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 136) (.int .u8) (.int .u8 g.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_finish.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64))

theorem aon_write_finish_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_write_in_progress" = some (136, (.bitField (.int .u32) 1 2)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_base" = some (144, (.ptr (.const_ (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_pos" = some (160, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_xso_st") "aon_buf_len" = some (152, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "aon_write_finish" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_aon_write_finish (aon_write_finish_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `error_to_want`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def error_to_want_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_error_to_want.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_error_to_want.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_error_to_want.retTy rv⌝

theorem error_to_want_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "error_to_want" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_error_to_want (error_to_want_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `need_notifier_for_domain_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def need_notifier_for_domain_flags_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_need_notifier_for_domain_flags.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_need_notifier_for_domain_flags.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_need_notifier_for_domain_flags.retTy rv⌝

theorem need_notifier_for_domain_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "need_notifier_for_domain_flags" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_need_notifier_for_domain_flags (need_notifier_for_domain_flags_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_deinit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_deinit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_deinit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_deinit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_deinit.retTy rv⌝

theorem ossl_quic_deinit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_deinit" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_deinit (ossl_quic_deinit_inferred_spec prog.tags) := by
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

/-- `ossl_quic_get_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_get_cipher_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_cipher.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_cipher.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_cipher.retTy rv⌝

theorem ossl_quic_get_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_get_cipher" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_cipher (ossl_quic_get_cipher_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_get_key_update_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_get_key_update_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_key_update_type.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_key_update_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_key_update_type.retTy rv⌝

theorem ossl_quic_get_key_update_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_get_key_update_type" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_get_key_update_type (ossl_quic_get_key_update_type_inferred_spec prog.tags) := by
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

/-- `ossl_quic_num_ciphers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_num_ciphers_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_num_ciphers.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_num_ciphers.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_num_ciphers.retTy rv⌝

theorem ossl_quic_num_ciphers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_num_ciphers" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_num_ciphers (ossl_quic_num_ciphers_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_obj_get0_engine`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_obj_get0_engine_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_engine.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_engine.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_engine.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))) g.2.2.2

theorem ossl_quic_obj_get0_engine_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_obj_st") "engine" = some (88, (.ptr (.typedef "QUIC_ENGINE" (.structTy "quic_engine_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_obj_get0_engine" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_engine (ossl_quic_obj_get0_engine_inferred_spec prog.tags) := by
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

/-- `ossl_quic_obj_get0_port`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_obj_get0_port_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_port.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_port.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_port.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_quic_obj_get0_port_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_obj_st") "port" = some (96, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_obj_get0_port" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_get0_port (ossl_quic_obj_get0_port_inferred_spec prog.tags) := by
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

/-- `ossl_quic_obj_set_domain_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_obj_set_domain_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_set_domain_flags.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_set_domain_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_set_domain_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_obj_set_domain_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_obj_st") "domain_flags" = some (104, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_obj_set_domain_flags" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_obj_set_domain_flags (ossl_quic_obj_set_domain_flags_inferred_spec prog.tags) := by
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

/-- `ossl_quic_renegotiate_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_renegotiate_check_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_renegotiate_check.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_renegotiate_check.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_renegotiate_check.retTy rv⌝

theorem ossl_quic_renegotiate_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_renegotiate_check" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_renegotiate_check (ossl_quic_renegotiate_check_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_has_recv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_has_recv_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_has_recv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_has_recv" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv (ossl_quic_stream_has_recv_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_has_recv_buffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_has_recv_buffer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv_buffer.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv_buffer.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv_buffer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_has_recv_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_has_recv_buffer" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_recv_buffer (ossl_quic_stream_has_recv_buffer_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_has_send`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_has_send_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_has_send_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_has_send" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send (ossl_quic_stream_has_send_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_has_send_buffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_has_send_buffer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send_buffer.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send_buffer.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send_buffer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_has_send_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_has_send_buffer" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_has_send_buffer (ossl_quic_stream_has_send_buffer_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_recv_is_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_recv_is_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_recv_is_reset.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_recv_is_reset.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 258 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_recv_is_reset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 258) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_recv_is_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "recv_state" = some (258, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_recv_is_reset" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_recv_is_reset (ossl_quic_stream_recv_is_reset_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_send_is_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_send_is_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_send_is_reset.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_send_is_reset.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 257 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_send_is_reset.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 257) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_send_is_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "send_state" = some (257, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_send_is_reset" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_quic_stream_send_is_reset (ossl_quic_stream_send_is_reset_inferred_spec prog.tags) := by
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

/-- `ossl_rio_notifier_as_fd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_rio_notifier_as_fd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_rio_notifier_as_fd.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_rio_notifier_as_fd.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_rio_notifier_as_fd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_rio_notifier_as_fd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rio_notifier_st") "rfd" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_rio_notifier_as_fd" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_ossl_rio_notifier_as_fd (ossl_rio_notifier_as_fd_inferred_spec prog.tags) := by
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

/-- `qc_get_effective_incoming_stream_policy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qc_get_effective_incoming_stream_policy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qc_get_effective_incoming_stream_policy.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qc_get_effective_incoming_stream_policy.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 8 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 360 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 340) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 360) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qc_get_effective_incoming_stream_policy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 336) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 340) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 360) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem qc_get_effective_incoming_stream_policy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_conn_st") "incoming_stream_policy" = some (360, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_conn_st") "default_xso" = some (176, (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_conn_st") "default_xso_created" = some (336, (.bitField (.int .u32) 1 4)))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_conn_st") "default_stream_mode" = some (340, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "qc_get_effective_incoming_stream_policy" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qc_get_effective_incoming_stream_policy (qc_get_effective_incoming_stream_policy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v2, v3, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `qctx_is_top_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def qctx_is_top_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qctx_is_top_level.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qctx_is_top_level.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qctx_is_top_level.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st"))) g.2.2.2.2.2

theorem qctx_is_top_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "qctx_st") "obj" = some (0, (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_obj_st") "parent_obj" = some (64, (.ptr (.typedef "QUIC_OBJ" (.structTy "quic_obj_st"))))) :
    PCMBodyValid prog cfg ext n "qctx_is_top_level" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_qctx_is_top_level (qctx_is_top_level_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `quic_set_last_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def quic_set_last_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_set_last_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_set_last_error.retTy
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
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_set_last_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_CONNECTION" (.structTy "quic_conn_st"))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st"))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 376) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 184) (.int .i32)

theorem quic_set_last_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "qctx_st") "in_io" = some (52, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "qctx_st") "is_stream" = some (40, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "qctx_st") "qc" = some (24, (.ptr (.typedef "QUIC_CONNECTION" (.structTy "quic_conn_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "quic_conn_st") "last_error" = some (376, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "qctx_st") "xso" = some (32, (.ptr (.typedef "QUIC_XSO" (.structTy "quic_xso_st")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "quic_xso_st") "last_error" = some (184, (.int .i32))) :
    PCMBodyValid prog cfg ext n "quic_set_last_error" OpenSSL.SslQuic.QuicImpl.sourceTU_fn_quic_set_last_error (quic_set_last_error_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, q, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicImpl

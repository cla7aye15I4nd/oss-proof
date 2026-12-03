import OpenSSL.Code.ssl.record.methods.«tls_common.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/record/methods/tls_common.c`: bodies proved under an inferred footprint

`OSSL_FUNC_rlayer_block_for_write`, `OSSL_FUNC_rlayer_get_urxe_packet`,
`OSSL_FUNC_rlayer_padding`, `OSSL_FUNC_rlayer_release_urxe_packet`, `OSSL_FUNC_rlayer_security`,
`OSSL_FUNC_rlayer_skip_early_data`, `tls_default_set_protocol_version`, `tls_get_alert_code`,
`tls_get_record_header_len`, `tls_processed_read_pending`, `tls_set_first_handshake`,
`tls_set_max_frag_len`, `tls_set_max_pipelines`, `tls_set_plain_alerts`, `tls_set_use_urxe`,
`tls_unprocessed_read_pending`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslRecordMethodsTlsCommon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_rlayer_block_for_write`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_block_for_write_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_block_for_write.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_block_for_write.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_block_for_write.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_block_for_write_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_block_for_write" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_block_for_write (OSSL_FUNC_rlayer_block_for_write_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rlayer_get_urxe_packet`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_get_urxe_packet_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_get_urxe_packet.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_get_urxe_packet.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_get_urxe_packet.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_get_urxe_packet_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_get_urxe_packet" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_get_urxe_packet (OSSL_FUNC_rlayer_get_urxe_packet_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rlayer_padding`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_padding_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_padding.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_padding.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_padding.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_padding_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_padding" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_padding (OSSL_FUNC_rlayer_padding_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rlayer_release_urxe_packet`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_release_urxe_packet_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_release_urxe_packet.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_release_urxe_packet.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_release_urxe_packet.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_release_urxe_packet_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_release_urxe_packet" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_release_urxe_packet (OSSL_FUNC_rlayer_release_urxe_packet_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rlayer_security`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_security_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_security.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_security.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_security.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_security_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_security" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_security (OSSL_FUNC_rlayer_security_inferred_spec prog.tags) := by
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

/-- `OSSL_FUNC_rlayer_skip_early_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_rlayer_skip_early_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_skip_early_data.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_skip_early_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_skip_early_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_rlayer_skip_early_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_rlayer_skip_early_data" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_OSSL_FUNC_rlayer_skip_early_data (OSSL_FUNC_rlayer_skip_early_data_inferred_spec prog.tags) := by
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

/-- `tls_default_set_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_default_set_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_default_set_protocol_version.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_default_set_protocol_version.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_default_set_protocol_version.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem tls_default_set_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_default_set_protocol_version" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_default_set_protocol_version (tls_default_set_protocol_version_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_get_alert_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_get_alert_code_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_alert_code.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_alert_code.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4104) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_alert_code.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4104) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem tls_get_alert_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "alert" = some (4104, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_get_alert_code" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_alert_code (tls_get_alert_code_inferred_spec prog.tags) := by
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

/-- `tls_get_record_header_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_get_record_header_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_record_header_len.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_record_header_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_record_header_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem tls_get_record_header_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "isdtls" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "tls_get_record_header_len" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_get_record_header_len (tls_get_record_header_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_processed_read_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_processed_read_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_processed_read_pending.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_processed_read_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4056 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4048) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4056) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_processed_read_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4048) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4056) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem tls_processed_read_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "curr_rec" = some (4056, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "num_recs" = some (4048, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "tls_processed_read_pending" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_processed_read_pending (tls_processed_read_pending_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_set_first_handshake`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_set_first_handshake_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_first_handshake.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_first_handshake.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 4176 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4176) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_first_handshake.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4176) (.int .i32)

theorem tls_set_first_handshake_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "is_first_handshake" = some (4176, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_set_first_handshake" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_first_handshake (tls_set_first_handshake_inferred_spec prog.tags) := by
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

/-- `tls_set_max_frag_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_set_max_frag_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_frag_len.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_frag_len.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 4180 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4180) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_frag_len.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4180) (.int .u32)

theorem tls_set_max_frag_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "max_frag_len" = some (4180, (.int .u32))) :
    PCMBodyValid prog cfg ext n "tls_set_max_frag_len" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_frag_len (tls_set_max_frag_len_inferred_spec prog.tags) := by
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

/-- `tls_set_max_pipelines`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_set_max_pipelines_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_pipelines.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_pipelines.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 4504 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4108) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4504) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_pipelines.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4108) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4504) (.typedef "size_t" (.int .u64))

theorem tls_set_max_pipelines_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "max_pipelines" = some (4504, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "read_ahead" = some (4108, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_set_max_pipelines" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_max_pipelines (tls_set_max_pipelines_inferred_spec prog.tags) := by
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

/-- `tls_set_plain_alerts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_set_plain_alerts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_plain_alerts.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_plain_alerts.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 4248 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4248) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_plain_alerts.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4248) (.int .i32)

theorem tls_set_plain_alerts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "allow_plain_alerts" = some (4248, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_set_plain_alerts" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_plain_alerts (tls_set_plain_alerts_inferred_spec prog.tags) := by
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

/-- `tls_set_use_urxe`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_set_use_urxe_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_use_urxe.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_use_urxe.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 4424 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 4424) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_use_urxe.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4424) (.int .u8)

theorem tls_set_use_urxe_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "use_urxe" = some (4424, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "tls_set_use_urxe" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_set_use_urxe (tls_set_use_urxe_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_unprocessed_read_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_unprocessed_read_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_unprocessed_read_pending.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_unprocessed_read_pending.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1728 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1728) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_unprocessed_read_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1728) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem tls_unprocessed_read_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "rbuf" = some (1696, (.typedef "TLS_BUFFER" (.structTy "tls_buffer_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "tls_buffer_st") "left" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "tls_unprocessed_read_pending" OpenSSL.SslRecordMethods.TlsCommon.sourceTU_fn_tls_unprocessed_read_pending (tls_unprocessed_read_pending_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslRecordMethodsTlsCommon

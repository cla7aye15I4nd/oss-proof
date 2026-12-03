import OpenSSL.Code.ssl.record.methods.«dtls_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/record/methods/dtls_meth.c`: bodies proved under an inferred footprint

`dtls13_plaintext_allows_type`, `dtls_get_bitmap`, `dtls_get_epoch`, `dtls_get_sequence_number`,
`dtls_prev_epoch_allows_type`, `dtls_set_curr_mtu`, `dtls_set_in_init`,
`dtls_set_sequence_number`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslRecordMethodsDtlsMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls13_plaintext_allows_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls13_plaintext_allows_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls13_plaintext_allows_type.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls13_plaintext_allows_type.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 4248 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4248) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls13_plaintext_allows_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4248) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)

theorem dtls13_plaintext_allows_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "allow_plain_alerts" = some (4248, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "role" = some (24, (.int .i32))) :
    PCMBodyValid prog cfg ext n "dtls13_plaintext_allows_type" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls13_plaintext_allows_type (dtls13_plaintext_allows_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v3, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_get_bitmap`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_get_bitmap_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_bitmap.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_bitmap.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_bitmap.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .u32)

theorem dtls_get_bitmap_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tls_rl_record_st") "epoch" = some (56, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "bitmap" = some (4280, (.typedef "DTLS_BITMAP" (.structTy "dtls_bitmap_st"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "dtls_get_bitmap" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_bitmap (dtls_get_bitmap_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v2, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_get_epoch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_get_epoch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_epoch.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_epoch.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_epoch.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem dtls_get_epoch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "dtls_get_epoch" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_epoch (dtls_get_epoch_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `dtls_get_sequence_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_get_sequence_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_sequence_number.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_sequence_number.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 4096 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_sequence_number.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem dtls_get_sequence_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "sequence" = some (4096, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "dtls_get_sequence_number" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_get_sequence_number (dtls_get_sequence_number_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `dtls_prev_epoch_allows_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_prev_epoch_allows_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_prev_epoch_allows_type.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_prev_epoch_allows_type.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_prev_epoch_allows_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem dtls_prev_epoch_allows_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "epoch" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "dtls_prev_epoch_allows_type" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_prev_epoch_allows_type (dtls_prev_epoch_allows_type_inferred_spec prog.tags) := by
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

/-- `dtls_set_curr_mtu`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_set_curr_mtu_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_curr_mtu.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_curr_mtu.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 4304 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4304) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_curr_mtu.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4304) (.typedef "size_t" (.int .u64))

theorem dtls_set_curr_mtu_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "curr_mtu" = some (4304, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dtls_set_curr_mtu" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_curr_mtu (dtls_set_curr_mtu_inferred_spec prog.tags) := by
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

/-- `dtls_set_in_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_set_in_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_in_init.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_in_init.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 4428 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4428) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_in_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4428) (.int .i32)

theorem dtls_set_in_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "in_init" = some (4428, (.int .i32))) :
    PCMBodyValid prog cfg ext n "dtls_set_in_init" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_in_init (dtls_set_in_init_inferred_spec prog.tags) := by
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

/-- `dtls_set_sequence_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_set_sequence_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_sequence_number.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_sequence_number.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 4096 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4096) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_sequence_number.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4096) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem dtls_set_sequence_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "sequence" = some (4096, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "dtls_set_sequence_number" OpenSSL.SslRecordMethods.DtlsMeth.sourceTU_fn_dtls_set_sequence_number (dtls_set_sequence_number_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslRecordMethodsDtlsMeth

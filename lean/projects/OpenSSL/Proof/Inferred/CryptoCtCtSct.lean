import OpenSSL.Code.crypto.ct.«ct_sct.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ct/ct_sct.c`: bodies proved under an inferred footprint

`SCT_get0_extensions`, `SCT_get0_log_id`, `SCT_get0_signature`, `SCT_get_log_entry_type`,
`SCT_get_signature_nid`, `SCT_get_source`, `SCT_get_timestamp`, `SCT_get_validation_status`,
`SCT_get_version`, `SCT_set_timestamp`, `ossl_check_SCT_freefunc_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCtCtSct

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SCT_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_extensions.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))

theorem SCT_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "ext" = some (48, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "ext_len" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SCT_get0_extensions" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_extensions (SCT_get0_extensions_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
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

/-- `SCT_get0_log_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get0_log_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_log_id.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_log_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_log_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))

theorem SCT_get0_log_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "log_id" = some (24, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "log_id_len" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SCT_get0_log_id" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_log_id (SCT_get0_log_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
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

/-- `SCT_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_signature.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_signature.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.int .u8))

theorem SCT_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "sig" = some (72, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "sig_len" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "SCT_get0_signature" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get0_signature (SCT_get0_signature_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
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

/-- `SCT_get_log_entry_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_log_entry_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_log_entry_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_log_entry_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "ct_log_entry_type_t" (.int .i32)) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_log_entry_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.typedef "ct_log_entry_type_t" (.int .i32)) (.int .i32 g.2.2.2)

theorem SCT_get_log_entry_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "entry_type" = some (88, (.typedef "ct_log_entry_type_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "SCT_get_log_entry_type" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_log_entry_type (SCT_get_log_entry_type_inferred_spec prog.tags) := by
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

/-- `SCT_get_signature_nid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_signature_nid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_signature_nid.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_signature_nid.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 65 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 65) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_signature_nid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 65) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem SCT_get_signature_nid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "version" = some (0, (.typedef "sct_version_t" (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "hash_alg" = some (64, (.int .u8)))
    (hfl2 : fieldLayout? prog.tags (.structTy "sct_st") "sig_alg" = some (65, (.int .u8)))
    (hen0 : enumConst? prog.tags "SCT_VERSION_V1" = some 0)
    (hgl0 : (prog.fnStatics "SCT_get_signature_nid" ++ prog.globalEnv).lookup "SCT_VERSION_V1" = none) :
    PCMBodyValid prog cfg ext n "SCT_get_signature_nid" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_signature_nid (SCT_get_signature_nid_inferred_spec prog.tags) := by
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

/-- `SCT_get_source`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_source_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_source.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_source.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 92 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 92) g.2.2.1 (.typedef "sct_source_t" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_source.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 92) g.2.2.1 (.typedef "sct_source_t" (.int .u32)) (.int .u32 g.2.2.2)

theorem SCT_get_source_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "source" = some (92, (.typedef "sct_source_t" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "SCT_get_source" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_source (SCT_get_source_inferred_spec prog.tags) := by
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

/-- `SCT_get_timestamp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_timestamp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_timestamp.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_timestamp.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_timestamp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem SCT_get_timestamp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "timestamp" = some (40, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "SCT_get_timestamp" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_timestamp (SCT_get_timestamp_inferred_spec prog.tags) := by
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

/-- `SCT_get_validation_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_validation_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_validation_status.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_validation_status.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "sct_validation_status_t" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_validation_status.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "sct_validation_status_t" (.int .u32)) (.int .u32 g.2.2.2)

theorem SCT_get_validation_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "validation_status" = some (96, (.typedef "sct_validation_status_t" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "SCT_get_validation_status" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_validation_status (SCT_get_validation_status_inferred_spec prog.tags) := by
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

/-- `SCT_get_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_get_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_version.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_version.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_version.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "sct_version_t" (.int .i32)) (.int .i32 g.2.2.2)

theorem SCT_get_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "version" = some (0, (.typedef "sct_version_t" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "SCT_get_version" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_get_version (SCT_get_version_inferred_spec prog.tags) := by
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

/-- `SCT_set_timestamp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SCT_set_timestamp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_set_timestamp.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_set_timestamp.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "sct_validation_status_t" (.int .u32))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_set_timestamp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "sct_validation_status_t" (.int .u32))

theorem SCT_set_timestamp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "sct_st") "timestamp" = some (40, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "sct_st") "validation_status" = some (96, (.typedef "sct_validation_status_t" (.int .u32))))
    (hen0 : enumConst? prog.tags "SCT_VALIDATION_STATUS_NOT_SET" = some 0)
    (hgl0 : (prog.fnStatics "SCT_set_timestamp" ++ prog.globalEnv).lookup "SCT_VALIDATION_STATUS_NOT_SET" = none) :
    PCMBodyValid prog cfg ext n "SCT_set_timestamp" OpenSSL.CryptoCt.CtSct.sourceTU_fn_SCT_set_timestamp (SCT_set_timestamp_inferred_spec prog.tags) := by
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

/-- `ossl_check_SCT_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SCT_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtSct.sourceTU_fn_ossl_check_SCT_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtSct.sourceTU_fn_ossl_check_SCT_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCt.CtSct.sourceTU_fn_ossl_check_SCT_freefunc_type.retTy rv⌝

theorem ossl_check_SCT_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SCT_freefunc_type" OpenSSL.CryptoCt.CtSct.sourceTU_fn_ossl_check_SCT_freefunc_type (ossl_check_SCT_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCtCtSct

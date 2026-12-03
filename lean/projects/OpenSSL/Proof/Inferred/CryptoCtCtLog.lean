import OpenSSL.Code.crypto.ct.«ct_log.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ct/ct_log.c`: bodies proved under an inferred footprint

`CTLOG_get0_log_id`, `CTLOG_get0_name`, `CTLOG_get0_public_key`,
`ossl_check_CTLOG_freefunc_type`, `ossl_check_CTLOG_sk_type`, `ossl_check_CTLOG_type`,
`ossl_check_const_CTLOG_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCtCtLog

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CTLOG_get0_log_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CTLOG_get0_log_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_log_id.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_log_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_log_id.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.typedef "size_t" (.int .u64))

theorem CTLOG_get0_log_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ctlog_st") "log_id" = some (24, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 32)))) :
    PCMBodyValid prog cfg ext n "CTLOG_get0_log_id" OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_log_id (CTLOG_get0_log_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `CTLOG_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CTLOG_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem CTLOG_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ctlog_st") "name" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "CTLOG_get0_name" OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_name (CTLOG_get0_name_inferred_spec prog.tags) := by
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

/-- `CTLOG_get0_public_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CTLOG_get0_public_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_public_key.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_public_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_public_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2

theorem CTLOG_get0_public_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ctlog_st") "public_key" = some (56, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "CTLOG_get0_public_key" OpenSSL.CryptoCt.CtLog.sourceTU_fn_CTLOG_get0_public_key (CTLOG_get0_public_key_inferred_spec prog.tags) := by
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

/-- `ossl_check_CTLOG_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CTLOG_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_freefunc_type.retTy rv⌝

theorem ossl_check_CTLOG_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CTLOG_freefunc_type" OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_freefunc_type (ossl_check_CTLOG_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CTLOG_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CTLOG_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_sk_type.retTy rv⌝

theorem ossl_check_CTLOG_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CTLOG_sk_type" OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_sk_type (ossl_check_CTLOG_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_CTLOG_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CTLOG_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_type.retTy rv⌝

theorem ossl_check_CTLOG_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CTLOG_type" OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_CTLOG_type (ossl_check_CTLOG_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_CTLOG_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_CTLOG_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_const_CTLOG_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_const_CTLOG_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_const_CTLOG_sk_type.retTy rv⌝

theorem ossl_check_const_CTLOG_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_CTLOG_sk_type" OpenSSL.CryptoCt.CtLog.sourceTU_fn_ossl_check_const_CTLOG_sk_type (ossl_check_const_CTLOG_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCtCtLog

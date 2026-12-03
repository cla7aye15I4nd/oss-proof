import OpenSSL.Code.crypto.ct.«ct_policy.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ct/ct_policy.c`: bodies proved under an inferred footprint

`CT_POLICY_EVAL_CTX_get0_cert`, `CT_POLICY_EVAL_CTX_get0_issuer`,
`CT_POLICY_EVAL_CTX_get0_log_store`, `CT_POLICY_EVAL_CTX_get_time`,
`CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE`, `CT_POLICY_EVAL_CTX_set_time`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCtCtPolicy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CT_POLICY_EVAL_CTX_get0_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_get0_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_cert.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem CT_POLICY_EVAL_CTX_get0_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "cert" = some (0, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_get0_cert" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_cert (CT_POLICY_EVAL_CTX_get0_cert_inferred_spec prog.tags) := by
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

/-- `CT_POLICY_EVAL_CTX_get0_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_get0_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem CT_POLICY_EVAL_CTX_get0_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "issuer" = some (8, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_get0_issuer" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_issuer (CT_POLICY_EVAL_CTX_get0_issuer_inferred_spec prog.tags) := by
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

/-- `CT_POLICY_EVAL_CTX_get0_log_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_get0_log_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_log_store.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_log_store.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_log_store.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))) g.2.2.2

theorem CT_POLICY_EVAL_CTX_get0_log_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "log_store" = some (16, (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_get0_log_store" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get0_log_store (CT_POLICY_EVAL_CTX_get0_log_store_inferred_spec prog.tags) := by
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

/-- `CT_POLICY_EVAL_CTX_get_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_get_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get_time.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get_time.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get_time.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem CT_POLICY_EVAL_CTX_get_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "epoch_time_in_ms" = some (24, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_get_time" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_get_time (CT_POLICY_EVAL_CTX_get_time_inferred_spec prog.tags) := by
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

/-- `CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st")))

theorem CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "log_store" = some (16, (.ptr (.typedef "CTLOG_STORE" (.structTy "ctlog_store_st"))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE (CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `CT_POLICY_EVAL_CTX_set_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CT_POLICY_EVAL_CTX_set_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_time.params.map (·.ty)
  retTy := OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_time.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_time.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem CT_POLICY_EVAL_CTX_set_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ct_policy_eval_ctx_st") "epoch_time_in_ms" = some (24, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "CT_POLICY_EVAL_CTX_set_time" OpenSSL.CryptoCt.CtPolicy.sourceTU_fn_CT_POLICY_EVAL_CTX_set_time (CT_POLICY_EVAL_CTX_set_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCtCtPolicy

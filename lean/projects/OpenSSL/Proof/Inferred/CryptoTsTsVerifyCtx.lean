import OpenSSL.Code.crypto.ts.«ts_verify_ctx.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ts/ts_verify_ctx.c`: bodies proved under an inferred footprint

`TS_VERIFY_CTX_add_flags`, `TS_VERIFY_CTX_set_certs`, `TS_VERIFY_CTX_set_data`,
`TS_VERIFY_CTX_set_flags`, `TS_VERIFY_CTX_set_store`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoTsTsVerifyCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TS_VERIFY_CTX_add_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_VERIFY_CTX_add_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_add_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_add_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_add_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32)

theorem TS_VERIFY_CTX_add_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_verify_ctx") "flags" = some (0, (.int .u32))) :
    PCMBodyValid prog cfg ext n "TS_VERIFY_CTX_add_flags" OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_add_flags (TS_VERIFY_CTX_add_flags_inferred_spec prog.tags) := by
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

/-- `TS_VERIFY_CTX_set_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_VERIFY_CTX_set_certs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_certs.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_certs.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "stack_st_X509"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_certs.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.structTy "stack_st_X509"))

theorem TS_VERIFY_CTX_set_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_verify_ctx") "certs" = some (16, (.ptr (.structTy "stack_st_X509")))) :
    PCMBodyValid prog cfg ext n "TS_VERIFY_CTX_set_certs" OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_certs (TS_VERIFY_CTX_set_certs_inferred_spec prog.tags) := by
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

/-- `TS_VERIFY_CTX_set_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_VERIFY_CTX_set_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_data.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.typedef "BIO" (.structTy "bio_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.typedef "BIO" (.structTy "bio_st")))

theorem TS_VERIFY_CTX_set_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_verify_ctx") "data" = some (56, (.ptr (.typedef "BIO" (.structTy "bio_st"))))) :
    PCMBodyValid prog cfg ext n "TS_VERIFY_CTX_set_data" OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_data (TS_VERIFY_CTX_set_data_inferred_spec prog.tags) := by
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

/-- `TS_VERIFY_CTX_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_VERIFY_CTX_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32)

theorem TS_VERIFY_CTX_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_verify_ctx") "flags" = some (0, (.int .u32))) :
    PCMBodyValid prog cfg ext n "TS_VERIFY_CTX_set_flags" OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_flags (TS_VERIFY_CTX_set_flags_inferred_spec prog.tags) := by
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

/-- `TS_VERIFY_CTX_set_store`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_VERIFY_CTX_set_store_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_store.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_store.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_store.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st")))

theorem TS_VERIFY_CTX_set_store_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_verify_ctx") "store" = some (8, (.ptr (.typedef "X509_STORE" (.structTy "x509_store_st"))))) :
    PCMBodyValid prog cfg ext n "TS_VERIFY_CTX_set_store" OpenSSL.CryptoTs.TsVerifyCtx.sourceTU_fn_TS_VERIFY_CTX_set_store (TS_VERIFY_CTX_set_store_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoTsTsVerifyCtx

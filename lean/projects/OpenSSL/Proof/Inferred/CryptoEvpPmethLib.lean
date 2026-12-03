import OpenSSL.Code.crypto.evp.«pmeth_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/pmeth_lib.c`: bodies proved under an inferred footprint

`EVP_PKEY_CTX_get0_libctx`, `EVP_PKEY_CTX_get0_peerkey`, `EVP_PKEY_CTX_get0_pkey`,
`EVP_PKEY_CTX_get0_propq`, `EVP_PKEY_CTX_get_app_data`, `EVP_PKEY_CTX_get_data`,
`EVP_PKEY_CTX_get_operation`, `EVP_PKEY_CTX_set0_keygen_info`, `EVP_PKEY_CTX_set_app_data`,
`EVP_PKEY_CTX_set_data`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpPmethLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_CTX_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem EVP_PKEY_CTX_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "libctx" = some (8, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get0_libctx" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_libctx (EVP_PKEY_CTX_get0_libctx_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get0_peerkey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get0_peerkey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_peerkey.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_peerkey.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_peerkey.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2

theorem EVP_PKEY_CTX_get0_peerkey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "peerkey" = some (128, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get0_peerkey" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_peerkey (EVP_PKEY_CTX_get0_peerkey_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get0_pkey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get0_pkey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_pkey.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_pkey.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_pkey.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2

theorem EVP_PKEY_CTX_get0_pkey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "pkey" = some (120, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get0_pkey" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_pkey (EVP_PKEY_CTX_get0_pkey_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get0_propq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get0_propq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_propq.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_propq.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_propq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem EVP_PKEY_CTX_get0_propq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "propquery" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get0_propq" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get0_propq (EVP_PKEY_CTX_get0_propq_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_app_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_app_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr .void) g.2.2.2

theorem EVP_PKEY_CTX_get_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "app_data" = some (88, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get_app_data" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_app_data (EVP_PKEY_CTX_get_app_data_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr .void) g.2.2.2

theorem EVP_PKEY_CTX_get_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "data" = some (136, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get_data" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_data (EVP_PKEY_CTX_get_data_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get_operation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get_operation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_operation.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_operation.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_operation.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_PKEY_CTX_get_operation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "operation" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get_operation" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_get_operation (EVP_PKEY_CTX_get_operation_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_set0_keygen_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_set0_keygen_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set0_keygen_info.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set0_keygen_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr (.int .i32)) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set0_keygen_info.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr (.int .i32)) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.int .i32)

theorem EVP_PKEY_CTX_set0_keygen_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "keygen_info" = some (104, (.ptr (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "keygen_info_count" = some (112, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_set0_keygen_info" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set0_keygen_info (EVP_PKEY_CTX_set0_keygen_info_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_CTX_set_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_set_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_app_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_app_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr .void)

theorem EVP_PKEY_CTX_set_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "app_data" = some (88, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_set_app_data" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_app_data (EVP_PKEY_CTX_set_app_data_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_set_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_set_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)

theorem EVP_PKEY_CTX_set_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "data" = some (136, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_set_data" OpenSSL.CryptoEvp.PmethLib.sourceTU_fn_EVP_PKEY_CTX_set_data (EVP_PKEY_CTX_set_data_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoEvpPmethLib

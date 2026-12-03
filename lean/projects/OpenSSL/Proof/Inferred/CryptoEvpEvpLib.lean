import OpenSSL.Code.crypto.evp.«evp_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/evp_lib.c`: bodies proved under an inferred footprint

`EVP_CIPHER_CTX_buf_noconst`, `EVP_CIPHER_CTX_cipher`, `EVP_CIPHER_CTX_get0_cipher`,
`EVP_CIPHER_CTX_get_app_data`, `EVP_CIPHER_CTX_get_cipher_data`, `EVP_CIPHER_CTX_is_encrypting`,
`EVP_CIPHER_CTX_set_app_data`, `EVP_CIPHER_CTX_set_cipher_data`, `EVP_CIPHER_CTX_test_flags`,
`EVP_CIPHER_get0_provider`, `EVP_CIPHER_get_block_size`, `EVP_CIPHER_get_flags`,
`EVP_CIPHER_get_iv_length`, `EVP_CIPHER_get_key_length`, `EVP_CIPHER_get_nid`,
`EVP_CIPHER_impl_ctx_size`, `EVP_MD_CTX_clear_flags`, `EVP_MD_CTX_get0_md`,
`EVP_MD_CTX_get0_md_data`, `EVP_MD_CTX_get_pkey_ctx`, `EVP_MD_CTX_md`, `EVP_MD_CTX_set_flags`,
`EVP_MD_CTX_test_flags`, `EVP_MD_get0_provider`, `EVP_MD_get_flags`, `EVP_MD_get_pkey_type`,
`EVP_MD_get_type`, `evp_cipher_get_number`, `evp_md_get_number`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEvpLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_CIPHER_CTX_buf_noconst`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_CIPHER_CTX_buf_noconst_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_buf_noconst.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_buf_noconst.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_buf_noconst.retTy rv⌝

theorem EVP_CIPHER_CTX_buf_noconst_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "buf" = some (48, (.array (.int .u8) (some 32)))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_buf_noconst" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_buf_noconst (EVP_CIPHER_CTX_buf_noconst_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_cipher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_cipher.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_cipher.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_cipher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2

theorem EVP_CIPHER_CTX_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "cipher" = some (0, (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_cipher" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_cipher (EVP_CIPHER_CTX_cipher_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_get0_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_get0_cipher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get0_cipher.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get0_cipher.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get0_cipher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) g.2.2.2

theorem EVP_CIPHER_CTX_get0_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "cipher" = some (0, (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_get0_cipher" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get0_cipher (EVP_CIPHER_CTX_get0_cipher_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_get_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_get_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_app_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_app_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr .void) g.2.2.2

theorem EVP_CIPHER_CTX_get_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "app_data" = some (88, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_get_app_data" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_app_data (EVP_CIPHER_CTX_get_app_data_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_get_cipher_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_get_cipher_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_cipher_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_cipher_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_cipher_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr .void) g.2.2.2

theorem EVP_CIPHER_CTX_get_cipher_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "cipher_data" = some (112, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_get_cipher_data" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_get_cipher_data (EVP_CIPHER_CTX_get_cipher_data_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_is_encrypting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_is_encrypting_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_is_encrypting.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_is_encrypting.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_is_encrypting.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_CIPHER_CTX_is_encrypting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "encrypt" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_is_encrypting" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_is_encrypting (EVP_CIPHER_CTX_is_encrypting_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_set_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_set_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_app_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_app_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr .void)

theorem EVP_CIPHER_CTX_set_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "app_data" = some (88, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_set_app_data" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_app_data (EVP_CIPHER_CTX_set_app_data_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_CTX_set_cipher_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_set_cipher_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_cipher_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_cipher_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 112) (.ptr .void) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_cipher_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.ptr .void)

theorem EVP_CIPHER_CTX_set_cipher_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "cipher_data" = some (112, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_set_cipher_data" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_set_cipher_data (EVP_CIPHER_CTX_set_cipher_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `EVP_CIPHER_CTX_test_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_CTX_test_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_test_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_test_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_test_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2)

theorem EVP_CIPHER_CTX_test_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_ctx_st") "flags" = some (104, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_CTX_test_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_CTX_test_flags (EVP_CIPHER_CTX_test_flags_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get0_provider`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get0_provider_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get0_provider.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get0_provider.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get0_provider.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2

theorem EVP_CIPHER_get0_provider_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "prov" = some (48, (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get0_provider" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get0_provider (EVP_CIPHER_get0_provider_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get_block_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get_block_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_block_size.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_block_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_block_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_CIPHER_get_block_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "block_size" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get_block_size" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_block_size (EVP_CIPHER_get_block_size_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem EVP_CIPHER_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_flags (EVP_CIPHER_get_flags_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get_iv_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get_iv_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_iv_length.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_iv_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_iv_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_CIPHER_get_iv_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "iv_len" = some (12, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get_iv_length" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_iv_length (EVP_CIPHER_get_iv_length_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get_key_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get_key_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_key_length.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_key_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_key_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_CIPHER_get_key_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "key_len" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get_key_length" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_key_length (EVP_CIPHER_get_key_length_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_get_nid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_CIPHER_get_nid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_nid.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_nid.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_nid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_CIPHER_get_nid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "nid" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_get_nid" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_get_nid (EVP_CIPHER_get_nid_inferred_spec prog.tags) := by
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

/-- `EVP_CIPHER_impl_ctx_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_CIPHER_impl_ctx_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_impl_ctx_size.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_impl_ctx_size.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_impl_ctx_size.retTy rv⌝

theorem EVP_CIPHER_impl_ctx_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "EVP_CIPHER_impl_ctx_size" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_CIPHER_impl_ctx_size (EVP_CIPHER_impl_ctx_size_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_clear_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)

theorem EVP_MD_CTX_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_clear_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_clear_flags (EVP_MD_CTX_clear_flags_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_get0_md`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_get0_md_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2

theorem EVP_MD_CTX_get0_md_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "reqdigest" = some (0, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_get0_md" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md (EVP_MD_CTX_get0_md_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_get0_md_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_MD_CTX_get0_md_data_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md_data.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md_data.retTy rv⌝

theorem EVP_MD_CTX_get0_md_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_get0_md_data" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get0_md_data (EVP_MD_CTX_get0_md_data_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_get_pkey_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_get_pkey_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get_pkey_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get_pkey_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get_pkey_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))) g.2.2.2

theorem EVP_MD_CTX_get_pkey_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "pctx" = some (24, (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_get_pkey_ctx" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_get_pkey_ctx (EVP_MD_CTX_get_pkey_ctx_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_md`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_md_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_md.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_md.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_md.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))) g.2.2.2

theorem EVP_MD_CTX_md_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "reqdigest" = some (0, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_md" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_md (EVP_MD_CTX_md_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)

theorem EVP_MD_CTX_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_set_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_set_flags (EVP_MD_CTX_set_flags_inferred_spec prog.tags) := by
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

/-- `EVP_MD_CTX_test_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_CTX_test_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_test_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_test_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_test_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2)

theorem EVP_MD_CTX_test_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_ctx_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_MD_CTX_test_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_CTX_test_flags (EVP_MD_CTX_test_flags_inferred_spec prog.tags) := by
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

/-- `EVP_MD_get0_provider`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_get0_provider_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get0_provider.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get0_provider.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get0_provider.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))) g.2.2.2

theorem EVP_MD_get0_provider_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_st") "prov" = some (56, (.ptr (.typedef "OSSL_PROVIDER" (.structTy "ossl_provider_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_MD_get0_provider" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get0_provider (EVP_MD_get0_provider_inferred_spec prog.tags) := by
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

/-- `EVP_MD_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem EVP_MD_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "EVP_MD_get_flags" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_flags (EVP_MD_get_flags_inferred_spec prog.tags) := by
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

/-- `EVP_MD_get_pkey_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_get_pkey_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_pkey_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_pkey_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_pkey_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_MD_get_pkey_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_st") "pkey_type" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_MD_get_pkey_type" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_pkey_type (EVP_MD_get_pkey_type_inferred_spec prog.tags) := by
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

/-- `EVP_MD_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_MD_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_MD_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_MD_get_type" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_EVP_MD_get_type (EVP_MD_get_type_inferred_spec prog.tags) := by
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

/-- `evp_cipher_get_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def evp_cipher_get_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_cipher_get_number.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_cipher_get_number.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_cipher_get_number.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem evp_cipher_get_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_cipher_st") "name_id" = some (28, (.int .i32))) :
    PCMBodyValid prog cfg ext n "evp_cipher_get_number" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_cipher_get_number (evp_cipher_get_number_inferred_spec prog.tags) := by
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

/-- `evp_md_get_number`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def evp_md_get_number_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_md_get_number.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_md_get_number.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_md_get_number.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem evp_md_get_number_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_md_st") "name_id" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "evp_md_get_number" OpenSSL.CryptoEvp.EvpLib.sourceTU_fn_evp_md_get_number (evp_md_get_number_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEvpLib

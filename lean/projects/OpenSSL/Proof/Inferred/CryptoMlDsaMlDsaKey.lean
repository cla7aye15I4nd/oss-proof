import OpenSSL.Code.crypto.ml_dsa.«ml_dsa_key.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ml_dsa/ml_dsa_key.c`: bodies proved under an inferred footprint

`matrix_init`, `ossl_ml_dsa_key_get0_libctx`, `ossl_ml_dsa_key_get_collision_strength_bits`,
`ossl_ml_dsa_key_get_name`, `ossl_ml_dsa_key_get_priv`, `ossl_ml_dsa_key_get_priv_len`,
`ossl_ml_dsa_key_get_prov_flags`, `ossl_ml_dsa_key_get_pub`, `ossl_ml_dsa_key_get_pub_len`,
`ossl_ml_dsa_key_get_security_category`, `ossl_ml_dsa_key_get_seed`,
`ossl_ml_dsa_key_get_sig_len`, `ossl_ml_dsa_key_matches`, `ossl_ml_dsa_key_params`, `vector_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `matrix_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def matrix_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_matrix_init.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_matrix_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_matrix_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64))

theorem matrix_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "matrix_st") "k" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "matrix_st") "l" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "matrix_st") "m_poly" = some (0, (.ptr (.typedef "POLY" (.structTy "poly_st"))))) :
    PCMBodyValid prog cfg ext n "matrix_init" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_matrix_init (matrix_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3⟩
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

/-- `ossl_ml_dsa_key_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_ml_dsa_key_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "libctx" = some (0, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get0_libctx" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get0_libctx (ossl_ml_dsa_key_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_collision_strength_bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_collision_strength_bits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_collision_strength_bits.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_collision_strength_bits.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_collision_strength_bits.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ossl_ml_dsa_key_get_collision_strength_bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "bit_strength" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_collision_strength_bits" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_collision_strength_bits (ossl_ml_dsa_key_get_collision_strength_bits_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_name.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem ossl_ml_dsa_key_get_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "alg" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_name" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_name (ossl_ml_dsa_key_get_name_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_priv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_priv_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2

theorem ossl_ml_dsa_key_get_priv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "priv_encoding" = some (168, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_priv" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv (ossl_ml_dsa_key_get_priv_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_priv_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_priv_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv_len.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem ossl_ml_dsa_key_get_priv_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "sk_len" = some (64, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_priv_len" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_priv_len (ossl_ml_dsa_key_get_priv_len_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_prov_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_prov_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_prov_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_prov_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_prov_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_ml_dsa_key_get_prov_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "prov_flags" = some (184, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_prov_flags" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_prov_flags (ossl_ml_dsa_key_get_prov_flags_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_pub`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_pub_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2

theorem ossl_ml_dsa_key_get_pub_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "pub_encoding" = some (160, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_pub" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub (ossl_ml_dsa_key_get_pub_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_pub_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_pub_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub_len.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem ossl_ml_dsa_key_get_pub_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "pk_len" = some (72, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_pub_len" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_pub_len (ossl_ml_dsa_key_get_pub_len_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_security_category`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_security_category_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_security_category.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_security_category.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 60 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 60) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_security_category.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 60) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ossl_ml_dsa_key_get_security_category_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "security_category" = some (60, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_security_category" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_security_category (ossl_ml_dsa_key_get_security_category_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_seed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_seed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_seed.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_seed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_seed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2

theorem ossl_ml_dsa_key_get_seed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "seed" = some (176, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_seed" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_seed (ossl_ml_dsa_key_get_seed_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_get_sig_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_get_sig_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_sig_len.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_sig_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 80) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_sig_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 80) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem ossl_ml_dsa_key_get_sig_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "sig_len" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_get_sig_len" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_get_sig_len (ossl_ml_dsa_key_get_sig_len_inferred_spec prog.tags) := by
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

/-- `ossl_ml_dsa_key_matches`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_matches_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_matches.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_matches.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_matches.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem ossl_ml_dsa_key_matches_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ml_dsa_params_st") "evp_type" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_matches" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_matches (ossl_ml_dsa_key_matches_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ml_dsa_key_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ml_dsa_key_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_params.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))) g.2.2.2

theorem ossl_ml_dsa_key_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ml_dsa_key_st") "params" = some (8, (.ptr (.const_ (.typedef "ML_DSA_PARAMS" (.structTy "ml_dsa_params_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_ml_dsa_key_params" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_ossl_ml_dsa_key_params (ossl_ml_dsa_key_params_inferred_spec prog.tags) := by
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

/-- `vector_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def vector_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_vector_init.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_vector_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_vector_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "POLY" (.structTy "poly_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64))

theorem vector_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "vector_st") "poly" = some (0, (.ptr (.typedef "POLY" (.structTy "poly_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "vector_st") "num_poly" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "vector_init" OpenSSL.CryptoMlDsa.MlDsaKey.sourceTU_fn_vector_init (vector_init_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaKey

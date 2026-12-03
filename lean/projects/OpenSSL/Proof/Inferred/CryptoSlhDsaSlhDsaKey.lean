import OpenSSL.Code.crypto.slh_dsa.«slh_dsa_key.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/slh_dsa/slh_dsa_key.c`: bodies proved under an inferred footprint

`ossl_slh_dsa_key_get0_libctx`, `ossl_slh_dsa_key_get_n`, `ossl_slh_dsa_key_get_name`,
`ossl_slh_dsa_key_get_priv`, `ossl_slh_dsa_key_get_priv_len`, `ossl_slh_dsa_key_get_pub`,
`ossl_slh_dsa_key_get_pub_len`, `ossl_slh_dsa_key_get_security_category`,
`ossl_slh_dsa_key_get_sig_len`, `ossl_slh_dsa_key_get_type`, `ossl_slh_dsa_key_has`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_slh_dsa_key_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_slh_dsa_key_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "libctx" = some (136, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get0_libctx" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get0_libctx (ossl_slh_dsa_key_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_n`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_n_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_n.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_n.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_n.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_n_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "n" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_n" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_n (ossl_slh_dsa_key_get_n_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_name.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem ossl_slh_dsa_key_get_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "alg" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_name" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_name (ossl_slh_dsa_key_get_name_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_priv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_priv_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_slh_dsa_key_get_priv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "has_priv" = some (152, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "priv" = some (0, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 128)))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_priv" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv (ossl_slh_dsa_key_get_priv_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_priv_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_priv_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv_len.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_priv_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "n" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_priv_len" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_priv_len (ossl_slh_dsa_key_get_priv_len_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_pub`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_pub_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2

theorem ossl_slh_dsa_key_get_pub_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "pub" = some (128, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_pub" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub (ossl_slh_dsa_key_get_pub_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_pub_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_pub_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub_len.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_pub_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "n" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_pub_len" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_pub_len (ossl_slh_dsa_key_get_pub_len_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_security_category`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_security_category_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_security_category.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_security_category.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_security_category.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 44) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_security_category_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "security_category" = some (44, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_security_category" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_security_category (ossl_slh_dsa_key_get_security_category_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_sig_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_sig_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_sig_len.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_sig_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 52) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_sig_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 52) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_sig_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "sig_len" = some (52, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_sig_len" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_sig_len (ossl_slh_dsa_key_get_sig_len_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_type.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "params" = some (160, (.ptr (.const_ (.typedef "SLH_DSA_PARAMS" (.structTy "slh_dsa_params_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_params_st") "type" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_get_type" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_get_type (ossl_slh_dsa_key_get_type_inferred_spec prog.tags) := by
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

/-- `ossl_slh_dsa_key_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_slh_dsa_key_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_has.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ossl_slh_dsa_key_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "pub" = some (128, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "slh_dsa_key_st") "has_priv" = some (152, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_slh_dsa_key_has" OpenSSL.CryptoSlhDsa.SlhDsaKey.sourceTU_fn_ossl_slh_dsa_key_has (ossl_slh_dsa_key_has_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey

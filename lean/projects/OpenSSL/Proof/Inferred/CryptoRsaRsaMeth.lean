import OpenSSL.Code.crypto.rsa.«rsa_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rsa/rsa_meth.c`: bodies proved under an inferred footprint

`RSA_meth_get0_app_data`, `RSA_meth_get0_name`, `RSA_meth_get_bn_mod_exp`, `RSA_meth_get_finish`,
`RSA_meth_get_flags`, `RSA_meth_get_init`, `RSA_meth_get_keygen`, `RSA_meth_get_mod_exp`,
`RSA_meth_get_multi_prime_keygen`, `RSA_meth_get_priv_dec`, `RSA_meth_get_priv_enc`,
`RSA_meth_get_pub_dec`, `RSA_meth_get_pub_enc`, `RSA_meth_get_sign`, `RSA_meth_get_verify`,
`RSA_meth_set0_app_data`, `RSA_meth_set_bn_mod_exp`, `RSA_meth_set_finish`, `RSA_meth_set_flags`,
`RSA_meth_set_init`, `RSA_meth_set_keygen`, `RSA_meth_set_mod_exp`,
`RSA_meth_set_multi_prime_keygen`, `RSA_meth_set_priv_dec`, `RSA_meth_set_priv_enc`,
`RSA_meth_set_pub_dec`, `RSA_meth_set_pub_enc`, `RSA_meth_set_sign`, `RSA_meth_set_verify`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRsaRsaMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_meth_get0_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get0_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_app_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_app_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem RSA_meth_get0_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "app_data" = some (80, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get0_app_data" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_app_data (RSA_meth_get0_app_data_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem RSA_meth_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "name" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get0_name" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get0_name (RSA_meth_get0_name_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_bn_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_bn_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_bn_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_bn_mod_exp.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_bn_mod_exp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false) g.2.2.2

theorem RSA_meth_get_bn_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "bn_mod_exp" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_bn_mod_exp" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_bn_mod_exp (RSA_meth_get_bn_mod_exp_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_finish`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_finish_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_finish.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_finish.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_finish.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false) g.2.2.2

theorem RSA_meth_get_finish_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "finish" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_finish" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_finish (RSA_meth_get_finish_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem RSA_meth_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "flags" = some (72, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_flags" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_flags (RSA_meth_get_flags_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_init.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false) g.2.2.2

theorem RSA_meth_get_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "init" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_init" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_init (RSA_meth_get_init_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_keygen.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_keygen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2

theorem RSA_meth_get_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_keygen" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_keygen" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_keygen (RSA_meth_get_keygen_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_mod_exp.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_mod_exp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false) g.2.2.2

theorem RSA_meth_get_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_mod_exp" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_mod_exp" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_mod_exp (RSA_meth_get_mod_exp_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_multi_prime_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_multi_prime_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_multi_prime_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_multi_prime_keygen.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_multi_prime_keygen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2

theorem RSA_meth_get_multi_prime_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_multi_prime_keygen" = some (112, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_multi_prime_keygen" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_multi_prime_keygen (RSA_meth_get_multi_prime_keygen_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_priv_dec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_priv_dec_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_dec.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_dec.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_dec.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2

theorem RSA_meth_get_priv_dec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_priv_dec" = some (32, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_priv_dec" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_dec (RSA_meth_get_priv_dec_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_priv_enc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_priv_enc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_enc.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_enc.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_enc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2

theorem RSA_meth_get_priv_enc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_priv_enc" = some (24, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_priv_enc" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_priv_enc (RSA_meth_get_priv_enc_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_pub_dec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_pub_dec_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_dec.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_dec.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_dec.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2

theorem RSA_meth_get_pub_dec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_pub_dec" = some (16, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_pub_dec" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_dec (RSA_meth_get_pub_dec_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_pub_enc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_pub_enc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_enc.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_enc.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_enc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false) g.2.2.2

theorem RSA_meth_get_pub_enc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_pub_enc" = some (8, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_pub_enc" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_pub_enc (RSA_meth_get_pub_enc_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_sign.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_sign.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false) g.2.2.2

theorem RSA_meth_get_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_sign" = some (88, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_sign" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_sign (RSA_meth_get_sign_inferred_spec prog.tags) := by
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

/-- `RSA_meth_get_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_get_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_verify.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_verify.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false) g.2.2.2

theorem RSA_meth_get_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_verify" = some (96, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_get_verify" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_get_verify (RSA_meth_get_verify_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set0_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set0_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set0_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set0_app_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.ptr (.int .i8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set0_app_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.ptr (.int .i8))

theorem RSA_meth_set0_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "app_data" = some (80, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set0_app_data" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set0_app_data (RSA_meth_set0_app_data_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_bn_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_bn_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_bn_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_bn_mod_exp.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_bn_mod_exp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false)

theorem RSA_meth_set_bn_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "bn_mod_exp" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_bn_mod_exp" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_bn_mod_exp (RSA_meth_set_bn_mod_exp_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_finish`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_finish_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_finish.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_finish.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_finish.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false)

theorem RSA_meth_set_finish_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "finish" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_finish" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_finish (RSA_meth_set_finish_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.int .i32)

theorem RSA_meth_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "flags" = some (72, (.int .i32))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_flags" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_flags (RSA_meth_set_flags_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_init.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_init.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false)

theorem RSA_meth_set_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "init" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_init" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_init (RSA_meth_set_init_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_keygen.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_keygen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)

theorem RSA_meth_set_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_keygen" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_keygen" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_keygen (RSA_meth_set_keygen_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_mod_exp.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_mod_exp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false)

theorem RSA_meth_set_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_mod_exp" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_mod_exp" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_mod_exp (RSA_meth_set_mod_exp_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_multi_prime_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_multi_prime_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_multi_prime_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_multi_prime_keygen.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_multi_prime_keygen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)

theorem RSA_meth_set_multi_prime_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_multi_prime_keygen" = some (112, (.fnPtr (.int .i32) [(.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_multi_prime_keygen" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_multi_prime_keygen (RSA_meth_set_multi_prime_keygen_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_priv_dec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_priv_dec_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_dec.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_dec.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_dec.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)

theorem RSA_meth_set_priv_dec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_priv_dec" = some (32, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_priv_dec" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_dec (RSA_meth_set_priv_dec_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_priv_enc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_priv_enc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_enc.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_enc.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_enc.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)

theorem RSA_meth_set_priv_enc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_priv_enc" = some (24, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_priv_enc" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_priv_enc (RSA_meth_set_priv_enc_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_pub_dec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_pub_dec_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_dec.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_dec.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_dec.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)

theorem RSA_meth_set_pub_dec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_pub_dec" = some (16, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_pub_dec" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_dec (RSA_meth_set_pub_dec_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_pub_enc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_pub_enc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_enc.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_enc.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_enc.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false)

theorem RSA_meth_set_pub_enc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_pub_enc" = some (8, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.ptr (.int .u8)), (.ptr (.typedef "RSA" (.structTy "rsa_st"))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_pub_enc" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_pub_enc (RSA_meth_set_pub_enc_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_sign.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_sign.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false)

theorem RSA_meth_set_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_sign" = some (88, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_sign" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_sign (RSA_meth_set_sign_inferred_spec prog.tags) := by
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

/-- `RSA_meth_set_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_meth_set_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_verify.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_verify.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false)

theorem RSA_meth_set_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_meth_st") "rsa_verify" = some (96, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.int .u8))), (.int .u32), (.ptr (.const_ (.typedef "RSA" (.structTy "rsa_st"))))] false))) :
    PCMBodyValid prog cfg ext n "RSA_meth_set_verify" OpenSSL.CryptoRsa.RsaMeth.sourceTU_fn_RSA_meth_set_verify (RSA_meth_set_verify_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRsaRsaMeth

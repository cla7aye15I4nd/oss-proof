import OpenSSL.Code.crypto.x509.«v3_conf.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_conf.c`: bodies proved under an inferred footprint

`X509V3_set_ctx`, `X509V3_set_nconf`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Conf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509V3_set_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509V3_set_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_ctx.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.2] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.typedef "X509_REQ" (.structTy "X509_req_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_ctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.typedef "X509_REQ" (.structTy "X509_req_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))

theorem X509V3_set_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "flags" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "issuer_cert" = some (8, (.ptr (.typedef "X509" (.structTy "x509_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "subject_cert" = some (16, (.ptr (.typedef "X509" (.structTy "x509_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "subject_req" = some (24, (.ptr (.typedef "X509_REQ" (.structTy "X509_req_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "crl" = some (32, (.ptr (.typedef "X509_CRL" (.structTy "X509_crl_st")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "db_meth" = some (40, (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st")))))
    (hfl6 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "db" = some (48, (.ptr .void)))
    (hfl7 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "issuer_pkey" = some (56, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))) :
    PCMBodyValid prog cfg ext n "X509V3_set_ctx" OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_ctx (X509V3_set_ctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, _x5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509V3_set_nconf`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509V3_set_nconf_inferred_spec (tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_nconf.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_nconf.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_nconf.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr .void)

theorem X509V3_set_nconf_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "db_meth" = some (40, (.ptr (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "v3_ext_ctx") "db" = some (48, (.ptr .void)))
    (hgv2 : (prog.fnStatics "X509V3_set_nconf" ++ prog.globalEnv).lookup "nconf_method" = some (b2, (.typedef "X509V3_CONF_METHOD" (.structTy "X509V3_CONF_METHOD_st")))) :
    PCMBodyValid prog cfg ext n "X509V3_set_nconf" OpenSSL.CryptoX509.V3Conf.sourceTU_fn_X509V3_set_nconf (X509V3_set_nconf_inferred_spec prog.tags b2) := by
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

end OpenSSL.Proof.Inferred.CryptoX509V3Conf

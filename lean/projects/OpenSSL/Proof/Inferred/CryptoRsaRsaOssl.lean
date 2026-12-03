import OpenSSL.Code.crypto.rsa.«rsa_ossl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rsa/rsa_ossl.c`: bodies proved under an inferred footprint

`RSA_PKCS1_OpenSSL`, `RSA_get_default_method`, `RSA_null_method`, `RSA_set_default_method`,
`rsa_ossl_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRsaRsaOssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_PKCS1_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSA_PKCS1_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_PKCS1_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_PKCS1_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_PKCS1_OpenSSL.retTy rv⌝

theorem RSA_PKCS1_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSA_PKCS1_OpenSSL" ++ prog.globalEnv).lookup "rsa_pkcs1_ossl_meth" = some (b0, (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st"))))) :
    PCMBodyValid prog cfg ext n "RSA_PKCS1_OpenSSL" OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_PKCS1_OpenSSL (RSA_PKCS1_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_get_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_get_default_method_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_get_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_get_default_method.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st")))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_get_default_method.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st")))) g.2

theorem RSA_get_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSA_get_default_method" ++ prog.globalEnv).lookup "default_RSA_meth" = some (b0, (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st")))))) :
    PCMBodyValid prog cfg ext n "RSA_get_default_method" OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_get_default_method (RSA_get_default_method_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_null_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSA_null_method_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_null_method.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_null_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_null_method.retTy rv⌝

theorem RSA_null_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "RSA_null_method" OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_null_method (RSA_null_method_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RSA_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st"))))

theorem RSA_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "RSA_set_default_method" ++ prog.globalEnv).lookup "default_RSA_meth" = some (b1, (.ptr (.const_ (.typedef "RSA_METHOD" (.structTy "rsa_meth_st")))))) :
    PCMBodyValid prog cfg ext n "RSA_set_default_method" OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_RSA_set_default_method (RSA_set_default_method_inferred_spec prog.tags b1) := by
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

/-- `rsa_ossl_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rsa_ossl_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_rsa_ossl_init.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_rsa_ossl_init.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 156 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 156) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_rsa_ossl_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 156) (.int .i32)

theorem rsa_ossl_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "rsa_st") "flags" = some (156, (.int .i32))) :
    PCMBodyValid prog cfg ext n "rsa_ossl_init" OpenSSL.CryptoRsa.RsaOssl.sourceTU_fn_rsa_ossl_init (rsa_ossl_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRsaRsaOssl

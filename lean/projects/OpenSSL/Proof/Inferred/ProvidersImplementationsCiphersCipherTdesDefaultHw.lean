import OpenSSL.Code.providers.implementations.ciphers.«cipher_tdes_default_hw.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/cipher_tdes_default_hw.c`: bodies proved under an inferred footprint

`ossl_prov_cipher_hw_tdes_ede2_cbc`, `ossl_prov_cipher_hw_tdes_ede2_cfb`,
`ossl_prov_cipher_hw_tdes_ede2_ecb`, `ossl_prov_cipher_hw_tdes_ede2_ofb`,
`ossl_prov_cipher_hw_tdes_ede3_cfb`, `ossl_prov_cipher_hw_tdes_ede3_cfb1`,
`ossl_prov_cipher_hw_tdes_ede3_cfb8`, `ossl_prov_cipher_hw_tdes_ede3_ofb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherTdesDefaultHw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede2_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede2_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cbc.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cbc.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede2_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede2_cbc" ++ prog.globalEnv).lookup "ede2_cbc" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede2_cbc" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cbc (ossl_prov_cipher_hw_tdes_ede2_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede2_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede2_cfb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cfb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cfb.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede2_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede2_cfb" ++ prog.globalEnv).lookup "ede2_cfb" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede2_cfb" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_cfb (ossl_prov_cipher_hw_tdes_ede2_cfb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede2_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede2_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ecb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ecb.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede2_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede2_ecb" ++ prog.globalEnv).lookup "ede2_ecb" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede2_ecb" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ecb (ossl_prov_cipher_hw_tdes_ede2_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede2_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede2_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ofb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ofb.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede2_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede2_ofb" ++ prog.globalEnv).lookup "ede2_ofb" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede2_ofb" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede2_ofb (ossl_prov_cipher_hw_tdes_ede2_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede3_cfb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede3_cfb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede3_cfb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede3_cfb" ++ prog.globalEnv).lookup "ede3_cfb" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede3_cfb" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb (ossl_prov_cipher_hw_tdes_ede3_cfb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede3_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede3_cfb1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb1.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb1.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede3_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede3_cfb1" ++ prog.globalEnv).lookup "ede3_cfb1" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede3_cfb1" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb1 (ossl_prov_cipher_hw_tdes_ede3_cfb1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede3_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede3_cfb8_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb8.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb8.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb8.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede3_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede3_cfb8" ++ prog.globalEnv).lookup "ede3_cfb8" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede3_cfb8" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_cfb8 (ossl_prov_cipher_hw_tdes_ede3_cfb8_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_tdes_ede3_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_tdes_ede3_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_ofb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_ofb.retTy rv⌝

theorem ossl_prov_cipher_hw_tdes_ede3_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_prov_cipher_hw_tdes_ede3_ofb" ++ prog.globalEnv).lookup "ede3_ofb" = some (b0, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_tdes_ede3_ofb" OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw.sourceTU_fn_ossl_prov_cipher_hw_tdes_ede3_ofb (ossl_prov_cipher_hw_tdes_ede3_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherTdesDefaultHw

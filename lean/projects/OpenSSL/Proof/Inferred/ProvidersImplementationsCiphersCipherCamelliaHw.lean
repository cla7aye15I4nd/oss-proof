import OpenSSL.Code.providers.implementations.ciphers.«cipher_camellia_hw.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/cipher_camellia_hw.c`: bodies proved under an inferred footprint

`ossl_prov_cipher_hw_camellia_cbc`, `ossl_prov_cipher_hw_camellia_cfb1`,
`ossl_prov_cipher_hw_camellia_cfb128`, `ossl_prov_cipher_hw_camellia_cfb8`,
`ossl_prov_cipher_hw_camellia_ctr`, `ossl_prov_cipher_hw_camellia_ecb`,
`ossl_prov_cipher_hw_camellia_ofb128`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherCamelliaHw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_cbc_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cbc.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cbc.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cbc.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_cbc" ++ prog.globalEnv).lookup "camellia_cbc" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_cbc" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cbc (ossl_prov_cipher_hw_camellia_cbc_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_cfb1_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb1.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb1.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb1.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_cfb1" ++ prog.globalEnv).lookup "camellia_cfb1" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_cfb1" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb1 (ossl_prov_cipher_hw_camellia_cfb1_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_cfb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_cfb128_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb128.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb128.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb128.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_cfb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_cfb128" ++ prog.globalEnv).lookup "camellia_cfb128" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_cfb128" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb128 (ossl_prov_cipher_hw_camellia_cfb128_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_cfb8_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb8.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb8.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb8.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_cfb8" ++ prog.globalEnv).lookup "camellia_cfb8" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_cfb8" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_cfb8 (ossl_prov_cipher_hw_camellia_cfb8_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_ctr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_ctr_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ctr.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ctr.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ctr.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_ctr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_ctr" ++ prog.globalEnv).lookup "camellia_ctr" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_ctr" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ctr (ossl_prov_cipher_hw_camellia_ctr_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_ecb_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ecb.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ecb.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ecb.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_ecb" ++ prog.globalEnv).lookup "camellia_ecb" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_ecb" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ecb (ossl_prov_cipher_hw_camellia_ecb_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_cipher_hw_camellia_ofb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_cipher_hw_camellia_ofb128_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ofb128.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ofb128.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ofb128.retTy rv⌝

theorem ossl_prov_cipher_hw_camellia_ofb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_prov_cipher_hw_camellia_ofb128" ++ prog.globalEnv).lookup "camellia_ofb128" = some (b1, (.const_ (.typedef "PROV_CIPHER_HW" (.structTy "prov_cipher_hw_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_cipher_hw_camellia_ofb128" OpenSSL.ProvidersImplementationsCiphers.CipherCamelliaHw.sourceTU_fn_ossl_prov_cipher_hw_camellia_ofb128 (ossl_prov_cipher_hw_camellia_ofb128_inferred_spec prog.tags b1) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsCiphersCipherCamelliaHw

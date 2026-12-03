import OpenSSL.Code.crypto.evp.«e_camellia.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_camellia.c`: bodies proved under an inferred footprint

`EVP_camellia_128_cbc`, `EVP_camellia_128_cfb1`, `EVP_camellia_128_cfb128`,
`EVP_camellia_128_cfb8`, `EVP_camellia_128_ctr`, `EVP_camellia_128_ecb`, `EVP_camellia_128_ofb`,
`EVP_camellia_192_cbc`, `EVP_camellia_192_cfb1`, `EVP_camellia_192_cfb128`,
`EVP_camellia_192_cfb8`, `EVP_camellia_192_ctr`, `EVP_camellia_192_ecb`, `EVP_camellia_192_ofb`,
`EVP_camellia_256_cbc`, `EVP_camellia_256_cfb1`, `EVP_camellia_256_cfb128`,
`EVP_camellia_256_cfb8`, `EVP_camellia_256_ctr`, `EVP_camellia_256_ecb`, `EVP_camellia_256_ofb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpECamellia

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cbc.retTy rv⌝

theorem EVP_camellia_128_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_cbc" ++ prog.globalEnv).lookup "camellia_128_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_cbc" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cbc (EVP_camellia_128_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_cfb1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb1.retTy rv⌝

theorem EVP_camellia_128_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_cfb1" ++ prog.globalEnv).lookup "camellia_128_cfb1" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_cfb1" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb1 (EVP_camellia_128_cfb1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_cfb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_cfb128_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb128.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb128.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb128.retTy rv⌝

theorem EVP_camellia_128_cfb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_cfb128" ++ prog.globalEnv).lookup "camellia_128_cfb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_cfb128" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb128 (EVP_camellia_128_cfb128_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_cfb8_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb8.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb8.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb8.retTy rv⌝

theorem EVP_camellia_128_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_cfb8" ++ prog.globalEnv).lookup "camellia_128_cfb8" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_cfb8" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_cfb8 (EVP_camellia_128_cfb8_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_ctr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_ctr_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ctr.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ctr.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ctr.retTy rv⌝

theorem EVP_camellia_128_ctr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_ctr" ++ prog.globalEnv).lookup "camellia_128_ctr" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_ctr" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ctr (EVP_camellia_128_ctr_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ecb.retTy rv⌝

theorem EVP_camellia_128_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_ecb" ++ prog.globalEnv).lookup "camellia_128_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_ecb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ecb (EVP_camellia_128_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_128_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_128_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ofb.retTy rv⌝

theorem EVP_camellia_128_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_128_ofb" ++ prog.globalEnv).lookup "camellia_128_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_128_ofb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_128_ofb (EVP_camellia_128_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cbc.retTy rv⌝

theorem EVP_camellia_192_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_cbc" ++ prog.globalEnv).lookup "camellia_192_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_cbc" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cbc (EVP_camellia_192_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_cfb1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb1.retTy rv⌝

theorem EVP_camellia_192_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_cfb1" ++ prog.globalEnv).lookup "camellia_192_cfb1" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_cfb1" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb1 (EVP_camellia_192_cfb1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_cfb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_cfb128_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb128.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb128.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb128.retTy rv⌝

theorem EVP_camellia_192_cfb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_cfb128" ++ prog.globalEnv).lookup "camellia_192_cfb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_cfb128" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb128 (EVP_camellia_192_cfb128_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_cfb8_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb8.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb8.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb8.retTy rv⌝

theorem EVP_camellia_192_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_cfb8" ++ prog.globalEnv).lookup "camellia_192_cfb8" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_cfb8" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_cfb8 (EVP_camellia_192_cfb8_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_ctr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_ctr_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ctr.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ctr.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ctr.retTy rv⌝

theorem EVP_camellia_192_ctr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_ctr" ++ prog.globalEnv).lookup "camellia_192_ctr" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_ctr" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ctr (EVP_camellia_192_ctr_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ecb.retTy rv⌝

theorem EVP_camellia_192_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_ecb" ++ prog.globalEnv).lookup "camellia_192_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_ecb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ecb (EVP_camellia_192_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_192_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_192_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ofb.retTy rv⌝

theorem EVP_camellia_192_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_192_ofb" ++ prog.globalEnv).lookup "camellia_192_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_192_ofb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_192_ofb (EVP_camellia_192_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cbc.retTy rv⌝

theorem EVP_camellia_256_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_cbc" ++ prog.globalEnv).lookup "camellia_256_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_cbc" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cbc (EVP_camellia_256_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_cfb1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb1.retTy rv⌝

theorem EVP_camellia_256_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_cfb1" ++ prog.globalEnv).lookup "camellia_256_cfb1" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_cfb1" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb1 (EVP_camellia_256_cfb1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_cfb128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_cfb128_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb128.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb128.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb128.retTy rv⌝

theorem EVP_camellia_256_cfb128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_cfb128" ++ prog.globalEnv).lookup "camellia_256_cfb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_cfb128" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb128 (EVP_camellia_256_cfb128_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_cfb8_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb8.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb8.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb8.retTy rv⌝

theorem EVP_camellia_256_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_cfb8" ++ prog.globalEnv).lookup "camellia_256_cfb8" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_cfb8" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_cfb8 (EVP_camellia_256_cfb8_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_ctr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_ctr_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ctr.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ctr.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ctr.retTy rv⌝

theorem EVP_camellia_256_ctr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_ctr" ++ prog.globalEnv).lookup "camellia_256_ctr" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_ctr" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ctr (EVP_camellia_256_ctr_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ecb.retTy rv⌝

theorem EVP_camellia_256_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_ecb" ++ prog.globalEnv).lookup "camellia_256_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_ecb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ecb (EVP_camellia_256_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_camellia_256_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_camellia_256_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ofb.retTy rv⌝

theorem EVP_camellia_256_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_camellia_256_ofb" ++ prog.globalEnv).lookup "camellia_256_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_camellia_256_ofb" OpenSSL.CryptoEvp.ECamellia.sourceTU_fn_EVP_camellia_256_ofb (EVP_camellia_256_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpECamellia

import OpenSSL.Code.crypto.evp.«e_des3.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/e_des3.c`: bodies proved under an inferred footprint

`EVP_des_ede`, `EVP_des_ede3`, `EVP_des_ede3_cbc`, `EVP_des_ede3_cfb1`, `EVP_des_ede3_cfb64`,
`EVP_des_ede3_cfb8`, `EVP_des_ede3_ecb`, `EVP_des_ede3_ofb`, `EVP_des_ede3_wrap`,
`EVP_des_ede_cbc`, `EVP_des_ede_cfb64`, `EVP_des_ede_ecb`, `EVP_des_ede_ofb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEDes3

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede.retTy rv⌝

theorem EVP_des_ede_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede" ++ prog.globalEnv).lookup "des_ede_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede (EVP_des_ede_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3.retTy rv⌝

theorem EVP_des_ede3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3" ++ prog.globalEnv).lookup "des_ede3_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3 (EVP_des_ede3_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cbc.retTy rv⌝

theorem EVP_des_ede3_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_cbc" ++ prog.globalEnv).lookup "des_ede3_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_cbc" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cbc (EVP_des_ede3_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_cfb1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_cfb1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb1.retTy rv⌝

theorem EVP_des_ede3_cfb1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_cfb1" ++ prog.globalEnv).lookup "des_ede3_cfb1" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_cfb1" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb1 (EVP_des_ede3_cfb1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_cfb64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_cfb64_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb64.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb64.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb64.retTy rv⌝

theorem EVP_des_ede3_cfb64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_cfb64" ++ prog.globalEnv).lookup "des_ede3_cfb64" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_cfb64" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb64 (EVP_des_ede3_cfb64_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_cfb8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_cfb8_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb8.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb8.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb8.retTy rv⌝

theorem EVP_des_ede3_cfb8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_cfb8" ++ prog.globalEnv).lookup "des_ede3_cfb8" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_cfb8" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_cfb8 (EVP_des_ede3_cfb8_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ecb.retTy rv⌝

theorem EVP_des_ede3_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_ecb" ++ prog.globalEnv).lookup "des_ede3_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_ecb" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ecb (EVP_des_ede3_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ofb.retTy rv⌝

theorem EVP_des_ede3_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_ofb" ++ prog.globalEnv).lookup "des_ede3_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_ofb" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_ofb (EVP_des_ede3_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede3_wrap`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede3_wrap_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_wrap.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_wrap.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_wrap.retTy rv⌝

theorem EVP_des_ede3_wrap_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede3_wrap" ++ prog.globalEnv).lookup "des3_wrap" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede3_wrap" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede3_wrap (EVP_des_ede3_wrap_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede_cbc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_cbc_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cbc.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cbc.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cbc.retTy rv⌝

theorem EVP_des_ede_cbc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede_cbc" ++ prog.globalEnv).lookup "des_ede_cbc" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede_cbc" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cbc (EVP_des_ede_cbc_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede_cfb64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_cfb64_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cfb64.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cfb64.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cfb64.retTy rv⌝

theorem EVP_des_ede_cfb64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede_cfb64" ++ prog.globalEnv).lookup "des_ede_cfb64" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede_cfb64" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_cfb64 (EVP_des_ede_cfb64_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede_ecb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_ecb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ecb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ecb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ecb.retTy rv⌝

theorem EVP_des_ede_ecb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede_ecb" ++ prog.globalEnv).lookup "des_ede_ecb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede_ecb" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ecb (EVP_des_ede_ecb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_des_ede_ofb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_des_ede_ofb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ofb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ofb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ofb.retTy rv⌝

theorem EVP_des_ede_ofb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_des_ede_ofb" ++ prog.globalEnv).lookup "des_ede_ofb" = some (b0, (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_des_ede_ofb" OpenSSL.CryptoEvp.EDes3.sourceTU_fn_EVP_des_ede_ofb (EVP_des_ede_ofb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEDes3

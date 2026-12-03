import OpenSSL.Code.crypto.evp.«legacy_sha.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/legacy_sha.c`: bodies proved under an inferred footprint

`EVP_sha1`, `EVP_sha224`, `EVP_sha256`, `EVP_sha384`, `EVP_sha3_224`, `EVP_sha3_256`,
`EVP_sha3_384`, `EVP_sha3_512`, `EVP_sha512`, `EVP_sha512_224`, `EVP_sha512_256`, `EVP_shake128`,
`EVP_shake256`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpLegacySha

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha1_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha1.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha1.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha1.retTy rv⌝

theorem EVP_sha1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha1" ++ prog.globalEnv).lookup "sha1_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha1" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha1 (EVP_sha1_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha224`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha224_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha224.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha224.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha224.retTy rv⌝

theorem EVP_sha224_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha224" ++ prog.globalEnv).lookup "sha224_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha224" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha224 (EVP_sha224_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha256.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha256.retTy rv⌝

theorem EVP_sha256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha256" ++ prog.globalEnv).lookup "sha256_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha256" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha256 (EVP_sha256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha384`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha384_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha384.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha384.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha384.retTy rv⌝

theorem EVP_sha384_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha384" ++ prog.globalEnv).lookup "sha384_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha384" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha384 (EVP_sha384_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha3_224`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha3_224_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_224.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_224.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_224.retTy rv⌝

theorem EVP_sha3_224_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha3_224" ++ prog.globalEnv).lookup "sha3_224_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha3_224" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_224 (EVP_sha3_224_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha3_256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha3_256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_256.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_256.retTy rv⌝

theorem EVP_sha3_256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha3_256" ++ prog.globalEnv).lookup "sha3_256_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha3_256" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_256 (EVP_sha3_256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha3_384`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha3_384_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_384.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_384.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_384.retTy rv⌝

theorem EVP_sha3_384_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha3_384" ++ prog.globalEnv).lookup "sha3_384_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha3_384" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_384 (EVP_sha3_384_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha3_512`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha3_512_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_512.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_512.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_512.retTy rv⌝

theorem EVP_sha3_512_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha3_512" ++ prog.globalEnv).lookup "sha3_512_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha3_512" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha3_512 (EVP_sha3_512_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha512`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha512_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512.retTy rv⌝

theorem EVP_sha512_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha512" ++ prog.globalEnv).lookup "sha512_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha512" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512 (EVP_sha512_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha512_224`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha512_224_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_224.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_224.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_224.retTy rv⌝

theorem EVP_sha512_224_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha512_224" ++ prog.globalEnv).lookup "sha512_224_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha512_224" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_224 (EVP_sha512_224_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_sha512_256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_sha512_256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_256.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_256.retTy rv⌝

theorem EVP_sha512_256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_sha512_256" ++ prog.globalEnv).lookup "sha512_256_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_sha512_256" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_sha512_256 (EVP_sha512_256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_shake128`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_shake128_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake128.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake128.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake128.retTy rv⌝

theorem EVP_shake128_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_shake128" ++ prog.globalEnv).lookup "shake128_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_shake128" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake128 (EVP_shake128_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_shake256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EVP_shake256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake256.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake256.retTy rv⌝

theorem EVP_shake256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_shake256" ++ prog.globalEnv).lookup "shake256_md" = some (b0, (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))) :
    PCMBodyValid prog cfg ext n "EVP_shake256" OpenSSL.CryptoEvp.LegacySha.sourceTU_fn_EVP_shake256 (EVP_shake256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpLegacySha

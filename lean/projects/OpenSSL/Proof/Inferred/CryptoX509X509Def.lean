import OpenSSL.Code.crypto.x509.«x509_def.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_def.c`: bodies proved under an inferred footprint

`X509_get_default_cert_area`, `X509_get_default_cert_dir`, `X509_get_default_cert_dir_env`,
`X509_get_default_cert_file`, `X509_get_default_cert_file_env`, `X509_get_default_private_dir`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Def

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_cert_area`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_cert_area_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_area.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_area.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_area.retTy rv⌝

theorem X509_get_default_cert_area_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_cert_area" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_area (X509_get_default_cert_area_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_cert_dir`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_cert_dir_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir.retTy rv⌝

theorem X509_get_default_cert_dir_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_cert_dir" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir (X509_get_default_cert_dir_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_cert_dir_env`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_cert_dir_env_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir_env.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir_env.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir_env.retTy rv⌝

theorem X509_get_default_cert_dir_env_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_cert_dir_env" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_dir_env (X509_get_default_cert_dir_env_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_cert_file`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_cert_file_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file.retTy rv⌝

theorem X509_get_default_cert_file_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_cert_file" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file (X509_get_default_cert_file_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_cert_file_env`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_cert_file_env_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file_env.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file_env.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file_env.retTy rv⌝

theorem X509_get_default_cert_file_env_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_cert_file_env" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_cert_file_env (X509_get_default_cert_file_env_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get_default_private_dir`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get_default_private_dir_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_private_dir.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_private_dir.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_private_dir.retTy rv⌝

theorem X509_get_default_private_dir_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "X509_get_default_private_dir" OpenSSL.CryptoX509.X509Def.sourceTU_fn_X509_get_default_private_dir (X509_get_default_private_dir_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Def

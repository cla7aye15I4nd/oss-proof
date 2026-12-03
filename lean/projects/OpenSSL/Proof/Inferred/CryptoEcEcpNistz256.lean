import OpenSSL.Code.crypto.ec.«ecp_nistz256.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ecp_nistz256.c`: bodies proved under an inferred footprint

`EC_GFp_nistz256_method`, `_booth_recode_w5`, `_booth_recode_w7`, `is_zero`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcpNistz256

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_GFp_nistz256_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EC_GFp_nistz256_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_EC_GFp_nistz256_method.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_EC_GFp_nistz256_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_EC_GFp_nistz256_method.retTy rv⌝

theorem EC_GFp_nistz256_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EC_GFp_nistz256_method" ++ prog.globalEnv).lookup "ret" = some (b0, (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GFp_nistz256_method" OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_EC_GFp_nistz256_method (EC_GFp_nistz256_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_booth_recode_w5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def _booth_recode_w5_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w5.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w5.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w5.retTy rv⌝

theorem _booth_recode_w5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "_booth_recode_w5" OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w5 (_booth_recode_w5_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_booth_recode_w7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def _booth_recode_w7_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w7.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w7.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w7.retTy rv⌝

theorem _booth_recode_w7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "_booth_recode_w7" OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn__booth_recode_w7 (_booth_recode_w7_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_zero_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_zero.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_zero.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_zero.retTy rv⌝

theorem is_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_zero" OpenSSL.CryptoEc.EcpNistz256.sourceTU_fn_is_zero (is_zero_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEcpNistz256

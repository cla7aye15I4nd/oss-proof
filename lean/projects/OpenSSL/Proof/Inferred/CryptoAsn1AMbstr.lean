import OpenSSL.Code.crypto.asn1.«a_mbstr.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_mbstr.c`: bodies proved under an inferred footprint

`__bswap_16`, `__bswap_32`, `is_unicode_surrogate`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1AMbstr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_16.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_16.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_16.retTy rv⌝

theorem __bswap_16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_16" OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_16 (__bswap_16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__bswap_32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __bswap_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_32.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_32.retTy rv⌝

theorem __bswap_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_32" OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn___bswap_32 (__bswap_32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_unicode_surrogate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_unicode_surrogate_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_surrogate.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_surrogate.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_surrogate.retTy rv⌝

theorem is_unicode_surrogate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "SURROGATE_MIN" = some 55296)
    (hgl0 : (prog.fnStatics "is_unicode_surrogate" ++ prog.globalEnv).lookup "SURROGATE_MIN" = none)
    (hen1 : enumConst? prog.tags "SURROGATE_MAX" = some 57343)
    (hgl1 : (prog.fnStatics "is_unicode_surrogate" ++ prog.globalEnv).lookup "SURROGATE_MAX" = none) :
    PCMBodyValid prog cfg ext n "is_unicode_surrogate" OpenSSL.CryptoAsn1.AMbstr.sourceTU_fn_is_unicode_surrogate (is_unicode_surrogate_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1AMbstr

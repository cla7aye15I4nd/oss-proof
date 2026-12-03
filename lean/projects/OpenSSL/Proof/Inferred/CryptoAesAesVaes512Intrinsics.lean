import OpenSSL.Code.crypto.aes.«aes_vaes512_intrinsics.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/aes/aes_vaes512_intrinsics.c`: bodies proved under an inferred footprint

`ossl_vaes512_cpu_capable`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAesAesVaes512Intrinsics

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_vaes512_cpu_capable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_vaes512_cpu_capable_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAes.AesVaes512Intrinsics.sourceTU_fn_ossl_vaes512_cpu_capable.params.map (·.ty)
  retTy := OpenSSL.CryptoAes.AesVaes512Intrinsics.sourceTU_fn_ossl_vaes512_cpu_capable.retTy
  ghost := Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 8 g.1 (.int .u32) (.int .u32 g.2.1) ∗
    PointsTo tags b0 12 g.1 (.int .u32) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAes.AesVaes512Intrinsics.sourceTU_fn_ossl_vaes512_cpu_capable.retTy rv⌝ ∗
    PointsTo tags b0 8 g.1 (.int .u32) (.int .u32 g.2.1) ∗
    PointsTo tags b0 12 g.1 (.int .u32) (.int .u32 g.2.2)

theorem ossl_vaes512_cpu_capable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_vaes512_cpu_capable" ++ prog.globalEnv).lookup "OPENSSL_ia32cap_P" = some (b0, (.array (.int .u32) none))) :
    PCMBodyValid prog cfg ext n "ossl_vaes512_cpu_capable" OpenSSL.CryptoAes.AesVaes512Intrinsics.sourceTU_fn_ossl_vaes512_cpu_capable (ossl_vaes512_cpu_capable_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0, v1⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAesAesVaes512Intrinsics

import OpenSSL.Code.crypto.«mem_sec.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/mem_sec.c`: bodies proved under an inferred footprint

`CRYPTO_secure_malloc_initialized`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoMemSec

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CRYPTO_secure_malloc_initialized`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CRYPTO_secure_malloc_initialized_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.MemSec.sourceTU_fn_CRYPTO_secure_malloc_initialized.params.map (·.ty)
  retTy := OpenSSL.Crypto.MemSec.sourceTU_fn_CRYPTO_secure_malloc_initialized.retTy
  ghost := Frac × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.MemSec.sourceTU_fn_CRYPTO_secure_malloc_initialized.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)

theorem CRYPTO_secure_malloc_initialized_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CRYPTO_secure_malloc_initialized" ++ prog.globalEnv).lookup "secure_mem_initialized" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "CRYPTO_secure_malloc_initialized" OpenSSL.Crypto.MemSec.sourceTU_fn_CRYPTO_secure_malloc_initialized (CRYPTO_secure_malloc_initialized_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoMemSec

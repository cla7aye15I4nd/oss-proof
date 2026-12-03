import OpenSSL.Code.crypto.evp.«evp_key.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/evp_key.c`: bodies proved under an inferred footprint

`EVP_get_pw_prompt`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEvpKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_get_pw_prompt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_get_pw_prompt_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.EvpKey.sourceTU_fn_EVP_get_pw_prompt.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.EvpKey.sourceTU_fn_EVP_get_pw_prompt.retTy
  ghost := Frac × BitVec 8
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i8) (.int .i8 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.EvpKey.sourceTU_fn_EVP_get_pw_prompt.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i8) (.int .i8 g.2)

theorem EVP_get_pw_prompt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EVP_get_pw_prompt" ++ prog.globalEnv).lookup "prompt_string" = some (b0, (.array (.int .i8) (some 80)))) :
    PCMBodyValid prog cfg ext n "EVP_get_pw_prompt" OpenSSL.CryptoEvp.EvpKey.sourceTU_fn_EVP_get_pw_prompt (EVP_get_pw_prompt_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEvpKey

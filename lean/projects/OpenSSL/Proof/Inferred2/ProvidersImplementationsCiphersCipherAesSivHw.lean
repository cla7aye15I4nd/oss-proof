import OpenSSL.Code.providers.implementations.ciphers.«cipher_aes_siv_hw.c»
import OpenSSL.Proof.Inferred.CryptoModesSiv128
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/ciphers/cipher_aes_siv_hw.c`: bodies that call functions

`aes_siv_setspeed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCipherAesSivHw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aes_siv_setspeed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_siv128_speed`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aes_siv_setspeed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw.sourceTU_fn_aes_siv_setspeed.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw.sourceTU_fn_aes_siv_setspeed.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 84 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 84) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw.sourceTU_fn_aes_siv_setspeed.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 84) (.int .i32)

theorem aes_siv_setspeed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "aes_siv_setspeed" ++ prog.globalEnv).lookup "ossl_siv128_speed" = none)
    (hce0 : enumConst? prog.tags "ossl_siv128_speed" = none)
    (hcp0 : prog.fnProtos "ossl_siv128_speed" = some ((OpenSSL.Proof.Inferred.CryptoModesSiv128.ossl_siv128_speed_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoModesSiv128.ossl_siv128_speed_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoModesSiv128.ossl_siv128_speed_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_siv128_speed" (OpenSSL.Proof.Inferred.CryptoModesSiv128.ossl_siv128_speed_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_siv_ctx_st") "siv" = some (24, (.typedef "SIV128_CONTEXT" (.structTy "siv128_context")))) :
    PCMBodyValid prog cfg ext n "aes_siv_setspeed" OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw.sourceTU_fn_aes_siv_setspeed (aes_siv_setspeed_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsCiphersCipherAesSivHw

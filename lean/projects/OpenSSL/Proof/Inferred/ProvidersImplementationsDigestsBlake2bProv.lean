import OpenSSL.Code.providers.implementations.digests.«blake2b_prov.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/digests/blake2b_prov.c`: bodies proved under an inferred footprint

`ossl_blake2b_param_set_digest_length`, `ossl_blake2b_param_set_key_length`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsBlake2bProv

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_blake2b_param_set_digest_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_blake2b_param_set_digest_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_digest_length.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_digest_length.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_digest_length.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem ossl_blake2b_param_set_digest_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "blake2b_param_st") "digest_length" = some (0, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "ossl_blake2b_param_set_digest_length" OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_digest_length (ossl_blake2b_param_set_digest_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_blake2b_param_set_key_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_blake2b_param_set_key_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_key_length.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_key_length.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2] ∧ g.2.1 + 1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_key_length.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem ossl_blake2b_param_set_key_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "blake2b_param_st") "key_length" = some (1, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "ossl_blake2b_param_set_key_length" OpenSSL.ProvidersImplementationsDigests.Blake2bProv.sourceTU_fn_ossl_blake2b_param_set_key_length (ossl_blake2b_param_set_key_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsBlake2bProv

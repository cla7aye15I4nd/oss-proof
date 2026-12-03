import OpenSSL.Code.providers.implementations.macs.«blake2b_mac.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/macs/blake2b_mac.c`: bodies proved under an inferred footprint

`blake2_gettable_ctx_params`, `blake2_mac_settable_ctx_params`, `blake2_mac_size`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsMacsBlake2bMac

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `blake2_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def blake2_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_gettable_ctx_params.retTy rv⌝

theorem blake2_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "blake2_gettable_ctx_params" ++ prog.globalEnv).lookup "blake2_get_ctx_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 3)))) :
    PCMBodyValid prog cfg ext n "blake2_gettable_ctx_params" OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_gettable_ctx_params (blake2_gettable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `blake2_mac_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def blake2_mac_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_settable_ctx_params.retTy rv⌝

theorem blake2_mac_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "blake2_mac_settable_ctx_params" ++ prog.globalEnv).lookup "blake2_mac_set_ctx_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "blake2_mac_settable_ctx_params" OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_settable_ctx_params (blake2_mac_settable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `blake2_mac_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def blake2_mac_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_size.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)

theorem blake2_mac_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "blake2_mac_data_st") "params" = some (240, (.typedef "BLAKE2B_PARAM" (.structTy "blake2b_param_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "blake2b_param_st") "digest_length" = some (0, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "blake2_mac_size" OpenSSL.ProvidersImplementationsMacs.Blake2bMac.sourceTU_fn_blake2_mac_size (blake2_mac_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsMacsBlake2bMac

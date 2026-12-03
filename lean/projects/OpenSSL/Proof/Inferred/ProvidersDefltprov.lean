import OpenSSL.Code.providers.«defltprov.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/defltprov.c`: bodies proved under an inferred footprint

`deflt_gettable_params`, `deflt_query`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersDefltprov

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `deflt_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def deflt_gettable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_gettable_params.params.map (·.ty)
  retTy := OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_gettable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_gettable_params.retTy rv⌝

theorem deflt_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "deflt_gettable_params" ++ prog.globalEnv).lookup "deflt_param_types" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "deflt_gettable_params" OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_gettable_params (deflt_gettable_params_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `deflt_query`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def deflt_query_inferred_spec (tags : TypeEnv) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) (_b7 : BlockId) (_b8 : BlockId) (_b9 : BlockId) (_b10 : BlockId) (_b11 : BlockId) (_b12 : BlockId) (_b13 : BlockId) (_b14 : BlockId) (_b15 : BlockId) (_b16 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_query.params.map (·.ty)
  retTy := OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_query.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_query.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)

theorem deflt_query_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId} {b8 : BlockId} {b9 : BlockId} {b10 : BlockId} {b11 : BlockId} {b12 : BlockId} {b13 : BlockId} {b14 : BlockId} {b15 : BlockId} {b16 : BlockId}
    (hgv3 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_digests" = some (b3, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 35))))
    (hgv4 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "exported_ciphers" = some (b4, (.array (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st")) (some 141))))
    (hgv5 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_macs" = some (b5, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 10))))
    (hgv6 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_kdfs" = some (b6, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 23))))
    (hgv7 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_rands" = some (b7, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 6))))
    (hgv8 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_keymgmt" = some (b8, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 45))))
    (hgv9 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_keyexch" = some (b9, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 8))))
    (hgv10 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_signature" = some (b10, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 60))))
    (hgv11 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_asym_cipher" = some (b11, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 3))))
    (hgv12 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_asym_kem" = some (b12, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 15))))
    (hgv13 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_encoder" = some (b13, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 242))))
    (hgv14 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_decoder" = some (b14, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 77))))
    (hgv15 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_store" = some (b15, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 2))))
    (hgv16 : (prog.fnStatics "deflt_query" ++ prog.globalEnv).lookup "deflt_skeymgmt" = some (b16, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 3)))) :
    PCMBodyValid prog cfg ext n "deflt_query" OpenSSL.Providers.Defltprov.sourceTU_fn_deflt_query (deflt_query_inferred_spec prog.tags b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersDefltprov

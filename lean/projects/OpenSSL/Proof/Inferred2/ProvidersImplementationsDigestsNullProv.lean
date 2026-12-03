import OpenSSL.Code.providers.implementations.digests.«null_prov.c»
import OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv
import OpenSSL.Proof.Inferred.ProvidersProvRunning
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/digests/null_prov.c`: bodies that call functions

`nullmd_internal_final`, `nullmd_internal_init`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsDigestsNullProv

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nullmd_internal_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `null_final`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nullmd_internal_final_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_final.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_final.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_final.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem nullmd_internal_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "nullmd_internal_final" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "nullmd_internal_final" ++ prog.globalEnv).lookup "null_final" = none)
    (hce1 : enumConst? prog.tags "null_final" = none)
    (hcp1 : prog.fnProtos "null_final" = some ((OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_final_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_final_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_final_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "null_final" (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_final_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "nullmd_internal_final" OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_final (nullmd_internal_final_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nullmd_internal_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `null_init`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nullmd_internal_init_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_init.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_init.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_init.retTy rv⌝

theorem nullmd_internal_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "nullmd_internal_init" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "nullmd_internal_init" ++ prog.globalEnv).lookup "null_init" = none)
    (hce1 : enumConst? prog.tags "null_init" = none)
    (hcp1 : prog.fnProtos "null_init" = some ((OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_init_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_init_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "null_init" (OpenSSL.Proof.Inferred.ProvidersImplementationsDigestsNullProv.null_init_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "nullmd_internal_init" OpenSSL.ProvidersImplementationsDigests.NullProv.sourceTU_fn_nullmd_internal_init (nullmd_internal_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

end OpenSSL.Proof.Inferred2.ProvidersImplementationsDigestsNullProv

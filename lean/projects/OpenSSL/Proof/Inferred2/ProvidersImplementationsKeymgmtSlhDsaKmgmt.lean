import OpenSSL.Code.providers.implementations.keymgmt.«slh_dsa_kmgmt.c»
import OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey
import OpenSSL.Proof.Inferred.ProvidersProvRunning
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/keymgmt/slh_dsa_kmgmt.c`: bodies that call functions

`slh_dsa_has`, `slh_dsa_load`, `slh_dsa_self_check`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtSlhDsaKmgmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `slh_dsa_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`, `ossl_slh_dsa_key_has`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def slh_dsa_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_has.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × Val × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 152 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem slh_dsa_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "slh_dsa_has" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "slh_dsa_has" ++ prog.globalEnv).lookup "ossl_slh_dsa_key_has" = none)
    (hce1 : enumConst? prog.tags "ossl_slh_dsa_key_has" = none)
    (hcp1 : prog.fnProtos "ossl_slh_dsa_key_has" = some ((OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey.ossl_slh_dsa_key_has_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey.ossl_slh_dsa_key_has_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey.ossl_slh_dsa_key_has_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_slh_dsa_key_has" (OpenSSL.Proof.Inferred.CryptoSlhDsaSlhDsaKey.ossl_slh_dsa_key_has_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "slh_dsa_has" OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_has (slh_dsa_has_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `slh_dsa_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def slh_dsa_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_load.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_load.retTy
  ghost := BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "SLH_DSA_KEY" (.structTy "slh_dsa_key_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "SLH_DSA_KEY" (.structTy "slh_dsa_key_st")))

theorem slh_dsa_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "slh_dsa_load" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "slh_dsa_load" OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_load (slh_dsa_load_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `slh_dsa_self_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def slh_dsa_self_check_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_self_check.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_self_check.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_self_check.retTy rv⌝

theorem slh_dsa_self_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "slh_dsa_self_check" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "slh_dsa_self_check" OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt.sourceTU_fn_slh_dsa_self_check (slh_dsa_self_check_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtSlhDsaKmgmt

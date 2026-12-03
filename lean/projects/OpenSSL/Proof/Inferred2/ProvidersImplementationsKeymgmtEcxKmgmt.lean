import OpenSSL.Code.providers.implementations.keymgmt.«ecx_kmgmt.c»
import OpenSSL.Proof.Inferred.ProvidersProvRunning
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/keymgmt/ecx_kmgmt.c`: bodies that call functions

`ecx_has`, `ecx_load`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtEcxKmgmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecx_has`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecx_has_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_has.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_has.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 8 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_has.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2

theorem ecx_has_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecx_has" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ecx_key_st") "haspubkey" = some (16, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ecx_key_st") "privkey" = some (80, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "ecx_has" OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_has (ecx_has_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `ecx_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_prov_is_running`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecx_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_load.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_load.retTy
  ghost := BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "ECX_KEY" (.structTy "ecx_key_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ECX_KEY" (.structTy "ecx_key_st")))

theorem ecx_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ecx_load" ++ prog.globalEnv).lookup "ossl_prov_is_running" = none)
    (hce0 : enumConst? prog.tags "ossl_prov_is_running" = none)
    (hcp0 : prog.fnProtos "ossl_prov_is_running" = some ((OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_prov_is_running" (OpenSSL.Proof.Inferred.ProvidersProvRunning.ossl_prov_is_running_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ecx_load" OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt.sourceTU_fn_ecx_load (ecx_load_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred2.ProvidersImplementationsKeymgmtEcxKmgmt

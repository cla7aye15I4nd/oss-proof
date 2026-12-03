import OpenSSL.Code.crypto.«provider.c»
import OpenSSL.Proof.Inferred.CryptoProviderCore
import SepLogic.PCM.AutoSegment

/-!
# `crypto/provider.c`: bodies that call functions

`OSSL_PROVIDER_get0_dispatch`, `OSSL_PROVIDER_get0_name`, `OSSL_PROVIDER_get0_provider_ctx`.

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

namespace OpenSSL.Proof.Inferred2.CryptoProvider

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_PROVIDER_get0_dispatch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_provider_get0_dispatch`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_PROVIDER_get0_dispatch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_dispatch.params.map (·.ty)
  retTy := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_dispatch.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 224 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.ptr (.const_ (.typedef "OSSL_DISPATCH" (.structTy "ossl_dispatch_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_dispatch.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.1 (.ptr (.const_ (.typedef "OSSL_DISPATCH" (.structTy "ossl_dispatch_st")))) g.2.2.2

theorem OSSL_PROVIDER_get0_dispatch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "OSSL_PROVIDER_get0_dispatch" ++ prog.globalEnv).lookup "ossl_provider_get0_dispatch" = none)
    (hce0 : enumConst? prog.tags "ossl_provider_get0_dispatch" = none)
    (hcp0 : prog.fnProtos "ossl_provider_get0_dispatch" = some ((OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_get0_dispatch_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_get0_dispatch_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_get0_dispatch_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_provider_get0_dispatch" (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_get0_dispatch_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "OSSL_PROVIDER_get0_dispatch" OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_dispatch (OSSL_PROVIDER_get0_dispatch_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_PROVIDER_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_provider_name`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_PROVIDER_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_name.params.map (·.ty)
  retTy := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem OSSL_PROVIDER_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "OSSL_PROVIDER_get0_name" ++ prog.globalEnv).lookup "ossl_provider_name" = none)
    (hce0 : enumConst? prog.tags "ossl_provider_name" = none)
    (hcp0 : prog.fnProtos "ossl_provider_name" = some ((OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_name_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_name_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_name_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_provider_name" (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_name_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "OSSL_PROVIDER_get0_name" OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_name (OSSL_PROVIDER_get0_name_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_PROVIDER_get0_provider_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_provider_ctx`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_PROVIDER_get0_provider_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_provider_ctx.params.map (·.ty)
  retTy := OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_provider_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 216 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_provider_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 216) g.2.2.1 (.ptr .void) g.2.2.2

theorem OSSL_PROVIDER_get0_provider_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "OSSL_PROVIDER_get0_provider_ctx" ++ prog.globalEnv).lookup "ossl_provider_ctx" = none)
    (hce0 : enumConst? prog.tags "ossl_provider_ctx" = none)
    (hcp0 : prog.fnProtos "ossl_provider_ctx" = some ((OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_ctx_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_ctx_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_ctx_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_provider_ctx" (OpenSSL.Proof.Inferred.CryptoProviderCore.ossl_provider_ctx_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "OSSL_PROVIDER_get0_provider_ctx" OpenSSL.Crypto.Provider.sourceTU_fn_OSSL_PROVIDER_get0_provider_ctx (OSSL_PROVIDER_get0_provider_ctx_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoProvider

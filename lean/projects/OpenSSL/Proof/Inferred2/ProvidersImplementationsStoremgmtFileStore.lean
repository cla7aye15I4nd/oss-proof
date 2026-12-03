import OpenSSL.Code.providers.implementations.storemgmt.«file_store.c»
import OpenSSL.Proof.Inferred.CryptoStackStack
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/storemgmt/file_store.c`: bodies that call functions

`sk_OSSL_STORE_INFO_is_sorted`, `sk_OSSL_STORE_INFO_zero`.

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

namespace OpenSSL.Proof.Inferred2.ProvidersImplementationsStoremgmtFileStore

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sk_OSSL_STORE_INFO_is_sorted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_is_sorted`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_OSSL_STORE_INFO_is_sorted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_is_sorted.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_is_sorted.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_is_sorted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem sk_OSSL_STORE_INFO_is_sorted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_OSSL_STORE_INFO_is_sorted" ++ prog.globalEnv).lookup "OPENSSL_sk_is_sorted" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_is_sorted" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_is_sorted" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_is_sorted" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_is_sorted_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_OSSL_STORE_INFO_is_sorted" OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_is_sorted (sk_OSSL_STORE_INFO_is_sorted_inferred_spec prog.tags) := by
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

/-- `sk_OSSL_STORE_INFO_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `OPENSSL_sk_zero`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def sk_OSSL_STORE_INFO_zero_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_zero.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_zero.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_zero.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem sk_OSSL_STORE_INFO_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "sk_OSSL_STORE_INFO_zero" ++ prog.globalEnv).lookup "OPENSSL_sk_zero" = none)
    (hce0 : enumConst? prog.tags "OPENSSL_sk_zero" = none)
    (hcp0 : prog.fnProtos "OPENSSL_sk_zero" = some ((OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "OPENSSL_sk_zero" (OpenSSL.Proof.Inferred.CryptoStackStack.OPENSSL_sk_zero_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "sk_OSSL_STORE_INFO_zero" OpenSSL.ProvidersImplementationsStoremgmt.FileStore.sourceTU_fn_sk_OSSL_STORE_INFO_zero (sk_OSSL_STORE_INFO_zero_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.ProvidersImplementationsStoremgmtFileStore

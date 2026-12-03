import OpenSSL.Code.crypto.«mem.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/mem.c`: bodies proved under an inferred footprint

`CRYPTO_get_mem_functions`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoMem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CRYPTO_get_mem_functions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CRYPTO_get_mem_functions_inferred_spec (tags : TypeEnv) (b3 : BlockId) (b4 : BlockId) (b5 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Mem.sourceTU_fn_CRYPTO_get_mem_functions.params.map (·.ty)
  retTy := OpenSSL.Crypto.Mem.sourceTU_fn_CRYPTO_get_mem_functions.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "CRYPTO_malloc_fn" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "CRYPTO_realloc_fn" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "CRYPTO_free_fn" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsTo tags b3 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_malloc_fn" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_realloc_fn" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b5 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_free_fn" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Mem.sourceTU_fn_CRYPTO_get_mem_functions.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "CRYPTO_malloc_fn" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "CRYPTO_realloc_fn" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "CRYPTO_free_fn" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) ∗
    PointsTo tags b3 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_malloc_fn" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b4 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_realloc_fn" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags b5 0 g.2.2.2.2.2.2.1 (.typedef "CRYPTO_free_fn" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.int .i8))), (.int .i32)] false)) g.2.2.2.2.2.2.2.2.2

theorem CRYPTO_get_mem_functions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId}
    (hgv3 : (prog.fnStatics "CRYPTO_get_mem_functions" ++ prog.globalEnv).lookup "malloc_impl" = some (b3, (.typedef "CRYPTO_malloc_fn" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false))))
    (hgv4 : (prog.fnStatics "CRYPTO_get_mem_functions" ++ prog.globalEnv).lookup "realloc_impl" = some (b4, (.typedef "CRYPTO_realloc_fn" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32)] false))))
    (hgv5 : (prog.fnStatics "CRYPTO_get_mem_functions" ++ prog.globalEnv).lookup "free_impl" = some (b5, (.typedef "CRYPTO_free_fn" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.int .i8))), (.int .i32)] false)))) :
    PCMBodyValid prog cfg ext n "CRYPTO_get_mem_functions" OpenSSL.Crypto.Mem.sourceTU_fn_CRYPTO_get_mem_functions (CRYPTO_get_mem_functions_inferred_spec prog.tags b3 b4 b5) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoMem

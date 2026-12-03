import OpenSSL.Code.ssl.«priority_queue.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/priority_queue.c`: bodies proved under an inferred footprint

`ossl_pqueue_num`, `ossl_pqueue_peek`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslPriorityQueue

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_pqueue_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pqueue_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_num.params.map (·.ty)
  retTy := OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_pqueue_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_pqueue_st") "htop" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_pqueue_num" OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_num (ossl_pqueue_num_inferred_spec prog.tags) := by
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

/-- `ossl_pqueue_peek`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pqueue_peek_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_peek.params.map (·.ty)
  retTy := OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_peek.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "pq_heap_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_peek.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "pq_heap_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2

theorem ossl_pqueue_peek_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_pqueue_st") "htop" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_pqueue_st") "heap" = some (0, (.ptr (.structTy "pq_heap_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "pq_heap_st") "data" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_pqueue_peek" OpenSSL.Ssl.PriorityQueue.sourceTU_fn_ossl_pqueue_peek (ossl_pqueue_peek_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslPriorityQueue

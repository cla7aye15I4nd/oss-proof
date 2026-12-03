import OpenSSL.Code.ssl.quic.«quic_rcidm.c»
import OpenSSL.Proof.Inferred.SslPriorityQueue
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_rcidm.c`: bodies that call functions

`ossl_pqueue_RCID_num`, `ossl_pqueue_RCID_peek`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicRcidm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_pqueue_RCID_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_pqueue_num`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pqueue_RCID_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_pqueue_RCID_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_pqueue_RCID_num" ++ prog.globalEnv).lookup "ossl_pqueue_num" = none)
    (hce0 : enumConst? prog.tags "ossl_pqueue_num" = none)
    (hcp0 : prog.fnProtos "ossl_pqueue_num" = some ((OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_num_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_num_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_num_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_pqueue_num" (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_num_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_pqueue_RCID_num" OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_num (ossl_pqueue_RCID_num_inferred_spec prog.tags) := by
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

/-- `ossl_pqueue_RCID_peek`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_pqueue_peek`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pqueue_RCID_peek_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_peek.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_peek.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "pq_heap_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_peek.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "pq_heap_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2

theorem ossl_pqueue_RCID_peek_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_pqueue_RCID_peek" ++ prog.globalEnv).lookup "ossl_pqueue_peek" = none)
    (hce0 : enumConst? prog.tags "ossl_pqueue_peek" = none)
    (hcp0 : prog.fnProtos "ossl_pqueue_peek" = some ((OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_peek_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_peek_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_peek_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_pqueue_peek" (OpenSSL.Proof.Inferred.SslPriorityQueue.ossl_pqueue_peek_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_pqueue_RCID_peek" OpenSSL.SslQuic.QuicRcidm.sourceTU_fn_ossl_pqueue_RCID_peek (ossl_pqueue_RCID_peek_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicRcidm

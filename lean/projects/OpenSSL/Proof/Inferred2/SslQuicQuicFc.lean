import OpenSSL.Code.ssl.quic.«quic_fc.c»
import OpenSSL.Proof.Inferred.SslQuicQuicFc
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_fc.c`: bodies that call functions

`ossl_quic_rxfc_get_credit`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicFc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_rxfc_get_credit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_rxfc_get_cwm`, `ossl_quic_rxfc_get_swm`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_rxfc_get_credit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_credit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_credit.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_credit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem ossl_quic_rxfc_get_credit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_rxfc_get_credit" ++ prog.globalEnv).lookup "ossl_quic_rxfc_get_cwm" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_rxfc_get_cwm" = none)
    (hcp0 : prog.fnProtos "ossl_quic_rxfc_get_cwm" = some ((OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_cwm_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_cwm_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_cwm_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_rxfc_get_cwm" (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_cwm_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_quic_rxfc_get_credit" ++ prog.globalEnv).lookup "ossl_quic_rxfc_get_swm" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_rxfc_get_swm" = none)
    (hcp1 : prog.fnProtos "ossl_quic_rxfc_get_swm" = some ((OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_swm_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_swm_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_swm_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_rxfc_get_swm" (OpenSSL.Proof.Inferred.SslQuicQuicFc.ossl_quic_rxfc_get_swm_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_quic_rxfc_get_credit" OpenSSL.SslQuic.QuicFc.sourceTU_fn_ossl_quic_rxfc_get_credit (ossl_quic_rxfc_get_credit_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicFc

import OpenSSL.Code.ssl.quic.«quic_wire_pkt.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_wire_pkt.c`: bodies proved under an inferred footprint

`ossl_quic_wire_determine_pn_len`, `ossl_quic_wire_encode_pkt_hdr_pn`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicWirePkt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_wire_determine_pn_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_wire_determine_pn_len_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_determine_pn_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_determine_pn_len.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_determine_pn_len.retTy rv⌝

theorem ossl_quic_wire_determine_pn_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_wire_determine_pn_len" OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_determine_pn_len (ossl_quic_wire_determine_pn_len_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_wire_encode_pkt_hdr_pn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_wire_encode_pkt_hdr_pn_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_encode_pkt_hdr_pn.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_encode_pkt_hdr_pn.retTy
  ghost := BitVec 64 × BlockId × Nat × BitVec 64 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .int .u64 g.2.2.2.1] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (((Int.ofNat 0).bmod 4294967296).toNat < g.2.2.2.2.2.length) ∧ (((Int.ofNat 1).bmod 4294967296).toNat < g.2.2.2.2.2.length) ∧ (((Int.ofNat 2).bmod 4294967296).toNat < g.2.2.2.2.2.length) ∧ (((Int.ofNat 3).bmod 4294967296).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.1 g.2.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 Frac.full g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_encode_pkt_hdr_pn.retTy rv⌝

theorem ossl_quic_wire_encode_pkt_hdr_pn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_wire_encode_pkt_hdr_pn" OpenSSL.SslQuic.QuicWirePkt.sourceTU_fn_ossl_quic_wire_encode_pkt_hdr_pn (ossl_quic_wire_encode_pkt_hdr_pn_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, _x2, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicWirePkt

import OpenSSL.Code.ssl.quic.«quic_sstream.c»
import OpenSSL.Proof.Inferred.SslQuicQuicSstream
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_sstream.c`: bodies that call functions

`ossl_quic_sstream_get_buffer_used`, `ring_buf_avail`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicSstream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_sstream_get_buffer_used`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ring_buf_used`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_sstream_get_buffer_used_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_used.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_used.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_used.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem ossl_quic_sstream_get_buffer_used_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_sstream_get_buffer_used" ++ prog.globalEnv).lookup "ring_buf_used" = none)
    (hce0 : enumConst? prog.tags "ring_buf_used" = none)
    (hcp0 : prog.fnProtos "ring_buf_used" = some ((OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ring_buf_used" (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_sstream_st") "ring_buf" = some (0, (.structTy "ring_buf"))) :
    PCMBodyValid prog cfg ext n "ossl_quic_sstream_get_buffer_used" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ossl_quic_sstream_get_buffer_used (ossl_quic_sstream_get_buffer_used_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ring_buf_avail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ring_buf_used`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ring_buf_avail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_avail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_avail.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_avail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem ring_buf_avail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ring_buf_avail" ++ prog.globalEnv).lookup "ring_buf_used" = none)
    (hce0 : enumConst? prog.tags "ring_buf_used" = none)
    (hcp0 : prog.fnProtos "ring_buf_used" = some ((OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ring_buf_used" (OpenSSL.Proof.Inferred.SslQuicQuicSstream.ring_buf_used_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ring_buf") "alloc" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ring_buf_avail" OpenSSL.SslQuic.QuicSstream.sourceTU_fn_ring_buf_avail (ring_buf_avail_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicSstream

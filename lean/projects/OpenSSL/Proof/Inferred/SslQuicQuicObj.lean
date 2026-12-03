import OpenSSL.Code.ssl.quic.«quic_obj.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_obj.c`: bodies proved under an inferred footprint

`ossl_quic_obj_get0_handshake_layer`, `ossl_quic_obj_set_blocking_mode`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicObj

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_obj_get0_handshake_layer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_obj_get0_handshake_layer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_get0_handshake_layer.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_get0_handshake_layer.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_get0_handshake_layer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2)

theorem ossl_quic_obj_get0_handshake_layer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_obj_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_conn_st") "tls" = some (120, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_obj_get0_handshake_layer" OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_get0_handshake_layer (ossl_quic_obj_get0_handshake_layer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_obj_set_blocking_mode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_obj_set_blocking_mode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_set_blocking_mode.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_set_blocking_mode.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 112) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_set_blocking_mode.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.int .u8)

theorem ossl_quic_obj_set_blocking_mode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_obj_st") "req_blocking_mode" = some (112, (.bitField (.int .u32) 2 3))) :
    PCMBodyValid prog cfg ext n "ossl_quic_obj_set_blocking_mode" OpenSSL.SslQuic.QuicObj.sourceTU_fn_ossl_quic_obj_set_blocking_mode (ossl_quic_obj_set_blocking_mode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicObj

import OpenSSL.Code.ssl.quic.«quic_port.c»
import OpenSSL.Proof.Inferred.SslQuicQuicPort
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_port.c`: bodies that call functions

`ossl_quic_port_get_num_incoming_channels`, `ossl_quic_port_is_addressed`,
`ossl_quic_port_peek_incoming`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicQuicPort

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_port_get_num_incoming_channels`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_list_incoming_ch_num`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_get_num_incoming_channels_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_num_incoming_channels.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_num_incoming_channels.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_num_incoming_channels.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_quic_port_get_num_incoming_channels_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_port_get_num_incoming_channels" ++ prog.globalEnv).lookup "ossl_list_incoming_ch_num" = none)
    (hce0 : enumConst? prog.tags "ossl_list_incoming_ch_num" = none)
    (hcp0 : prog.fnProtos "ossl_list_incoming_ch_num" = some ((OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_num_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_num_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_num_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_list_incoming_ch_num" (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_num_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "incoming_channel_list" = some (96, (.typedef "OSSL_LIST_incoming_ch" (.structTy "ossl_list_st_incoming_ch")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_get_num_incoming_channels" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_get_num_incoming_channels (ossl_quic_port_get_num_incoming_channels_inferred_spec prog.tags) := by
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

/-- `ossl_quic_port_is_addressed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_quic_port_is_addressed_r`, `ossl_quic_port_is_addressed_w`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_is_addressed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 170 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 170) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_port_is_addressed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_port_is_addressed" ++ prog.globalEnv).lookup "ossl_quic_port_is_addressed_r" = none)
    (hce0 : enumConst? prog.tags "ossl_quic_port_is_addressed_r" = none)
    (hcp0 : prog.fnProtos "ossl_quic_port_is_addressed_r" = some ((OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_r_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_r_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_r_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_port_is_addressed_r" (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_r_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ossl_quic_port_is_addressed" ++ prog.globalEnv).lookup "ossl_quic_port_is_addressed_w" = none)
    (hce1 : enumConst? prog.tags "ossl_quic_port_is_addressed_w" = none)
    (hcp1 : prog.fnProtos "ossl_quic_port_is_addressed_w" = some ((OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_w_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_w_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_w_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ossl_quic_port_is_addressed_w" (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_quic_port_is_addressed_w_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_is_addressed" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_is_addressed (ossl_quic_port_is_addressed_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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

/-- `ossl_quic_port_peek_incoming`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_list_incoming_ch_head`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_port_peek_incoming_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_peek_incoming.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_peek_incoming.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_peek_incoming.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_quic_port_peek_incoming_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_quic_port_peek_incoming" ++ prog.globalEnv).lookup "ossl_list_incoming_ch_head" = none)
    (hce0 : enumConst? prog.tags "ossl_list_incoming_ch_head" = none)
    (hcp0 : prog.fnProtos "ossl_list_incoming_ch_head" = some ((OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_head_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_head_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_head_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_list_incoming_ch_head" (OpenSSL.Proof.Inferred.SslQuicQuicPort.ossl_list_incoming_ch_head_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_port_st") "incoming_channel_list" = some (96, (.typedef "OSSL_LIST_incoming_ch" (.structTy "ossl_list_st_incoming_ch")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_port_peek_incoming" OpenSSL.SslQuic.QuicPort.sourceTU_fn_ossl_quic_port_peek_incoming (ossl_quic_port_peek_incoming_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicQuicPort

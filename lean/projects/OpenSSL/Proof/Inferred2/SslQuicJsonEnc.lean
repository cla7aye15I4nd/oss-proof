import OpenSSL.Code.ssl.quic.«json_enc.c»
import OpenSSL.Proof.Inferred.SslQuicJsonEnc
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/json_enc.c`: bodies that call functions

`ossl_json_reset`, `ossl_json_set0_sink`.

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

namespace OpenSSL.Proof.Inferred2.SslQuicJsonEnc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_json_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `wbuf_clean`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_json_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_reset.params.map (·.ty)
  retTy := OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8) ∗
    PointsToAny tags g.1 (g.2 + 5) (.int .u8) ∗
    PointsToAny tags g.1 (g.2 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 72) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8) ∗
    PointsToAny tags g.1 (g.2 + 5) (.int .u8) ∗
    PointsToAny tags g.1 (g.2 + 64) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 72) (.typedef "size_t" (.int .u64))

theorem ossl_json_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_json_reset" ++ prog.globalEnv).lookup "wbuf_clean" = none)
    (hce0 : enumConst? prog.tags "wbuf_clean" = none)
    (hcp0 : prog.fnProtos "wbuf_clean" = some ((OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_clean_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_clean_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_clean_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "wbuf_clean" (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_clean_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_json_enc_st") "wbuf" = some (40, (.structTy "json_write_buf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_json_enc_st") "stack_end_byte" = some (72, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ossl_json_enc_st") "stack_end_bit" = some (5, (.int .u8)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ossl_json_enc_st") "error" = some (4, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_json_reset" OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_reset (ossl_json_reset_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_json_set0_sink`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `wbuf_set0_bio`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_json_set0_sink_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_set0_sink.params.map (·.ty)
  retTy := OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_set0_sink.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "BIO" (.structTy "bio_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_set0_sink.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "BIO" (.structTy "bio_st")))

theorem ossl_json_set0_sink_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_json_set0_sink" ++ prog.globalEnv).lookup "wbuf_set0_bio" = none)
    (hce0 : enumConst? prog.tags "wbuf_set0_bio" = none)
    (hcp0 : prog.fnProtos "wbuf_set0_bio" = some ((OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_set0_bio_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_set0_bio_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_set0_bio_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "wbuf_set0_bio" (OpenSSL.Proof.Inferred.SslQuicJsonEnc.wbuf_set0_bio_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_json_enc_st") "wbuf" = some (40, (.structTy "json_write_buf"))) :
    PCMBodyValid prog cfg ext n "ossl_json_set0_sink" OpenSSL.SslQuic.JsonEnc.sourceTU_fn_ossl_json_set0_sink (ossl_json_set0_sink_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslQuicJsonEnc

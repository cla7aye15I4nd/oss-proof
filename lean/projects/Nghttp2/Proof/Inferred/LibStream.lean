import Nghttp2.Code.lib.«nghttp2_stream.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_stream.c`: bodies proved under an inferred footprint

`nghttp2_stream_get_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibStream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_stream_get_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_stream_get_state_inferred_spec (tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Stream.streamTU_fn_nghttp2_stream_get_state.params.map (·.ty)
  retTy := Nghttp2.Lib.Stream.streamTU_fn_nghttp2_stream_get_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 117 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "nghttp2_stream_state" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 116) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 117) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Stream.streamTU_fn_nghttp2_stream_get_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "nghttp2_stream_state" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 116) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 117) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2)

theorem nghttp2_stream_get_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "flags" = some (116, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "shut_flags" = some (117, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "state" = some (0, (.typedef "nghttp2_stream_state" (.int .u32))))
    (hen0 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_IDLE" = some 1)
    (hgl0 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_IDLE" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_CLOSED" = some 7)
    (hgl1 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_CLOSED" = none)
    (hen2 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_RESERVED_LOCAL" = some 3)
    (hgl2 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_RESERVED_LOCAL" = none)
    (hen3 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_RESERVED_REMOTE" = some 4)
    (hgl3 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_RESERVED_REMOTE" = none)
    (hen4 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_HALF_CLOSED_REMOTE" = some 6)
    (hgl4 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_HALF_CLOSED_REMOTE" = none)
    (hen5 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_HALF_CLOSED_LOCAL" = some 5)
    (hgl5 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_HALF_CLOSED_LOCAL" = none)
    (hen6 : enumConst? prog.tags "NGHTTP2_STREAM_IDLE" = some 5)
    (hgl6 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_IDLE" = none)
    (hen7 : enumConst? prog.tags "NGHTTP2_STREAM_STATE_OPEN" = some 2)
    (hgl7 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_STATE_OPEN" = none)
    (hgv1 : (prog.fnStatics "nghttp2_stream_get_state" ++ prog.globalEnv).lookup "nghttp2_stream_root" = some (b1, (.typedef "nghttp2_stream" (.structTy "nghttp2_stream")))) :
    PCMBodyValid prog cfg ext n "nghttp2_stream_get_state" Nghttp2.Lib.Stream.streamTU_fn_nghttp2_stream_get_state (nghttp2_stream_get_state_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred.LibStream

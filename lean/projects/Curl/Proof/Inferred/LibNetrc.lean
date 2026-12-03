import Curl.Code.lib.«netrc.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/netrc.c`: bodies proved under an inferred footprint

`Curl_netrc_strerror`, `netrc_lexer_push`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibNetrc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_netrc_strerror`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_netrc_strerror_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_strerror.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_strerror.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_strerror.retTy rv⌝

theorem Curl_netrc_strerror_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "Curl_netrc_strerror" Curl.Lib.Netrc.sourceTU_fn_Curl_netrc_strerror (Curl_netrc_strerror_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `netrc_lexer_push`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def netrc_lexer_push_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_push.params.map (·.ty)
  retTy := Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_push.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 60 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 60) (.int .u8)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_push.retTy rv⌝

theorem netrc_lexer_push_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "netrc_lexer") "pushed" = some (60, .bool)) :
    PCMBodyValid prog cfg ext n "netrc_lexer_push" Curl.Lib.Netrc.sourceTU_fn_netrc_lexer_push (netrc_lexer_push_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibNetrc

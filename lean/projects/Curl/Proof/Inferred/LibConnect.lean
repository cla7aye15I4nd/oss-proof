import Curl.Code.lib.«connect.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/connect.c`: bodies proved under an inferred footprint

`Curl_conn_get_destination`, `Curl_conn_get_first_peer`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of
`Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibConnect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_destination`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_conn_get_destination_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination.retTy rv⌝

theorem Curl_conn_get_destination_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_destination" Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_destination (Curl_conn_get_destination_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_conn_get_first_peer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_conn_get_first_peer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.params.map (·.ty)
  retTy := Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 192) g.2.2.1 (.ptr (.structTy "Curl_peer")) g.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer.retTy rv⌝

theorem Curl_conn_get_first_peer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "connectdata") "socks_proxy" = some (168, (.structTy "proxy_info")))
    (hfl1 : fieldLayout? prog.tags (.structTy "proxy_info") "peer" = some (0, (.ptr (.structTy "Curl_peer"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "connectdata") "http_proxy" = some (192, (.structTy "proxy_info")))
    (hfl3 : fieldLayout? prog.tags (.structTy "connectdata") "via_peer" = some (24, (.ptr (.structTy "Curl_peer"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "connectdata") "origin" = some (16, (.ptr (.structTy "Curl_peer")))) :
    PCMBodyValid prog cfg ext n "Curl_conn_get_first_peer" Curl.Lib.Connect.sourceTU_fn_Curl_conn_get_first_peer (Curl_conn_get_first_peer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibConnect

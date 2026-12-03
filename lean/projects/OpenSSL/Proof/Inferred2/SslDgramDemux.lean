import OpenSSL.Code.ssl.«dgram_demux.c»
import OpenSSL.Proof.Inferred.SslDgramDemux
import SepLogic.PCM.AutoSegment

/-!
# `ssl/dgram_demux.c`: bodies that call functions

`ossl_dgram_demux_has_pending`.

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

namespace OpenSSL.Proof.Inferred2.SslDgramDemux

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_dgram_demux_has_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ossl_list_urxe_head`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dgram_demux_has_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_has_pending.params.map (·.ty)
  retTy := OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_has_pending.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_has_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "DGRAM_URXE" (.structTy "dgram_urxe_st"))) g.2.2.2

theorem ossl_dgram_demux_has_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ossl_dgram_demux_has_pending" ++ prog.globalEnv).lookup "ossl_list_urxe_head" = none)
    (hce0 : enumConst? prog.tags "ossl_list_urxe_head" = none)
    (hcp0 : prog.fnProtos "ossl_list_urxe_head" = some ((OpenSSL.Proof.Inferred.SslDgramDemux.ossl_list_urxe_head_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslDgramDemux.ossl_list_urxe_head_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslDgramDemux.ossl_list_urxe_head_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ossl_list_urxe_head" (OpenSSL.Proof.Inferred.SslDgramDemux.ossl_list_urxe_head_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "dgram_demux_st") "urx_pending" = some (80, (.typedef "DGRAM_URXE_LIST" (.typedef "OSSL_LIST_urxe" (.structTy "ossl_list_st_urxe"))))) :
    PCMBodyValid prog cfg ext n "ossl_dgram_demux_has_pending" OpenSSL.Ssl.DgramDemux.sourceTU_fn_ossl_dgram_demux_has_pending (ossl_dgram_demux_has_pending_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslDgramDemux

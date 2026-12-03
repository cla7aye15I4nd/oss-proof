import Krb5.Code.src.lib.gssapi.spnego.«negoex_util.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/spnego/negoex_util.c`: bodies that call functions

`negoex_release_context`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibGssapiSpnegoNegoexUtil

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `negoex_release_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_buf_free`, `release_all_mechs`, `krb5_free_context`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def negoex_release_context_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.NegoexUtil.sourceTU_fn_negoex_release_context.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.NegoexUtil.sourceTU_fn_negoex_release_context.retTy
  ghost := BlockId × Nat × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 192) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.1 ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 120) : Int))] ∗
    P1 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiSpnego.NegoexUtil.sourceTU_fn_negoex_release_context.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))

theorem negoex_release_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "negoex_release_context" ++ prog.globalEnv).lookup "k5_buf_free" = none)
    (hce0 : enumConst? prog.tags "k5_buf_free" = none)
    (hcp0 : prog.fnProtos "k5_buf_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_free" (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0))
    (hcl1 : (prog.fnStatics "negoex_release_context" ++ prog.globalEnv).lookup "release_all_mechs" = none)
    (hce1 : enumConst? prog.tags "release_all_mechs" = none)
    (hcp1 : prog.fnProtos "release_all_mechs" = some ((PCMFnSpec.handed [(.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "release_all_mechs" (PCMFnSpec.handed [(.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st")))] false .void P1))
    (hcl2 : (prog.fnStatics "negoex_release_context" ++ prog.globalEnv).lookup "krb5_free_context" = none)
    (hce2 : enumConst? prog.tags "krb5_free_context" = none)
    (hcp2 : prog.fnProtos "krb5_free_context" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_context" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "negoex_transcript" = some (120, (.structTy "k5buf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "kctx" = some (192, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))) :
    PCMBodyValid prog cfg ext n "negoex_release_context" Krb5.LibGssapiSpnego.NegoexUtil.sourceTU_fn_negoex_release_context (negoex_release_context_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiSpnegoNegoexUtil

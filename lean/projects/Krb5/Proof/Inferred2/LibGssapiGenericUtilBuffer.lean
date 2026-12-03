import Krb5.Code.src.lib.gssapi.generic.«util_buffer.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/generic/util_buffer.c`: bodies that call functions

`gssint_g_make_string_buffer`.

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

namespace Krb5.Proof.Inferred2.LibGssapiGenericUtilBuffer

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gssint_g_make_string_buffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `strlen`, `gssalloc_strdup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def gssint_g_make_string_buffer_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilBuffer.sourceTU_fn_gssint_g_make_string_buffer.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilBuffer.sourceTU_fn_gssint_g_make_string_buffer.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr .void) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilBuffer.sourceTU_fn_gssint_g_make_string_buffer.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr .void)

theorem gssint_g_make_string_buffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssint_g_make_string_buffer" ++ prog.globalEnv).lookup "strlen" = none)
    (hce0 : enumConst? prog.tags "strlen" = none)
    (hcp0 : prog.fnProtos "strlen" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "strlen" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.int .u64) P0))
    (hcl1 : (prog.fnStatics "gssint_g_make_string_buffer" ++ prog.globalEnv).lookup "gssalloc_strdup" = none)
    (hce1 : enumConst? prog.tags "gssalloc_strdup" = none)
    (hcp1 : prog.fnProtos "gssalloc_strdup" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssalloc_strdup" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "gssint_g_make_string_buffer" Krb5.LibGssapiGeneric.UtilBuffer.sourceTU_fn_gssint_g_make_string_buffer (gssint_g_make_string_buffer_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiGenericUtilBuffer

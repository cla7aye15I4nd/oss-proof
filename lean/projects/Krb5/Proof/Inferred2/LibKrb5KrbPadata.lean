import Krb5.Code.src.lib.krb5.krb.«padata.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/padata.c`: bodies that call functions

`k5_free_pa_data_element`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbPadata

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_free_pa_data_element`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_free_pa_data_element_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Padata.sourceTU_fn_k5_free_pa_data_element.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Padata.sourceTU_fn_k5_free_pa_data_element.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Padata.sourceTU_fn_k5_free_pa_data_element.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.1

theorem k5_free_pa_data_element_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_pa_data_element" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_pa_data") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "k5_free_pa_data_element" Krb5.LibKrb5Krb.Padata.sourceTU_fn_k5_free_pa_data_element (k5_free_pa_data_element_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbPadata

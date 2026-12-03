import Krb5.Code.src.lib.krb5.krb.«response_items.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/response_items.c`: bodies that call functions

`k5_response_items_free`, `k5_response_items_new`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbResponseItems

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_response_items_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_response_items_reset`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_response_items_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_free.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_free.retTy
  ghost := BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_free.retTy rv⌝

theorem k5_response_items_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_response_items_free" ++ prog.globalEnv).lookup "k5_response_items_reset" = none)
    (hce0 : enumConst? prog.tags "k5_response_items_reset" = none)
    (hcp0 : prog.fnProtos "k5_response_items_reset" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_response_items_reset" (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st")))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_response_items_free" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "k5_response_items_free" Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_free (k5_response_items_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_response_items_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_response_items_new_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_new.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_new.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))) ∗
    P0 g.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "k5_response_items" (CTy.structTy "k5_response_items_st"))))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_new.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st")))

theorem k5_response_items_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_response_items_new" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "k5_response_items_new" Krb5.LibKrb5Krb.ResponseItems.sourceTU_fn_k5_response_items_new (k5_response_items_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbResponseItems

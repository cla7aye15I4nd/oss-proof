import Krb5.Code.src.lib.apputils.«udppktinfo.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/apputils/udppktinfo.c`: bodies that call functions

`set_pktinfo`.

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

namespace Krb5.Proof.Inferred2.LibApputilsUdppktinfo

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_pktinfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `set_ipv4_recvpktinfo`, `set_ipv6_recvpktinfo`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_pktinfo_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibApputils.Udppktinfo.sourceTU_fn_set_pktinfo.params.map (·.ty)
  retTy := Krb5.LibApputils.Udppktinfo.sourceTU_fn_set_pktinfo.retTy
  ghost := BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2.1]⌝ ∗
    P0 g.2.2.1 [Val.int IntKind.i32 g.1] ∗
    P1 g.2.2.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibApputils.Udppktinfo.sourceTU_fn_set_pktinfo.retTy rv⌝

theorem set_pktinfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "set_pktinfo" ++ prog.globalEnv).lookup "set_ipv4_recvpktinfo" = none)
    (hce0 : enumConst? prog.tags "set_ipv4_recvpktinfo" = none)
    (hcp0 : prog.fnProtos "set_ipv4_recvpktinfo" = some ((PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "set_ipv4_recvpktinfo" (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "set_pktinfo" ++ prog.globalEnv).lookup "set_ipv6_recvpktinfo" = none)
    (hce1 : enumConst? prog.tags "set_ipv6_recvpktinfo" = none)
    (hcp1 : prog.fnProtos "set_ipv6_recvpktinfo" = some ((PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "set_ipv6_recvpktinfo" (PCMFnSpec.handed [(.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1)) :
    PCMBodyValid prog cfg ext n "set_pktinfo" Krb5.LibApputils.Udppktinfo.sourceTU_fn_set_pktinfo (set_pktinfo_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0, gc1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Krb5.Proof.Inferred2.LibApputilsUdppktinfo

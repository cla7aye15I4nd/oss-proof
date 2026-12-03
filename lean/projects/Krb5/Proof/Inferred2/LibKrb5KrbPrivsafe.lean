import Krb5.Code.src.lib.krb5.krb.«privsafe.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/privsafe.c`: bodies that call functions

`k5_privsafe_check_seqnum`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbPrivsafe

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_privsafe_check_seqnum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `chk_heimdal_seqnum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_privsafe_check_seqnum_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Privsafe.sourceTU_fn_k5_privsafe_check_seqnum.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Privsafe.sourceTU_fn_k5_privsafe_check_seqnum.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 68 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 64) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 68) g.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.int IntKind.u32 g.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Privsafe.sourceTU_fn_k5_privsafe_check_seqnum.retTy rv⌝

theorem k5_privsafe_check_seqnum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_privsafe_check_seqnum" ++ prog.globalEnv).lookup "chk_heimdal_seqnum" = none)
    (hce0 : enumConst? prog.tags "chk_heimdal_seqnum" = none)
    (hcp0 : prog.fnProtos "chk_heimdal_seqnum" = some ((PCMFnSpec.handed [(.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "chk_heimdal_seqnum" (PCMFnSpec.handed [(.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "krb5_boolean" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "remote_seq_number" = some (68, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_auth_context") "auth_context_flags" = some (64, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "k5_privsafe_check_seqnum" Krb5.LibKrb5Krb.Privsafe.sourceTU_fn_k5_privsafe_check_seqnum (k5_privsafe_check_seqnum_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbPrivsafe

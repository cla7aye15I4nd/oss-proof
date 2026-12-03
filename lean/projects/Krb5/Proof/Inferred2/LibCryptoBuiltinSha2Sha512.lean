import Krb5.Code.src.lib.crypto.builtin.sha2.«sha512.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/sha2/sha512.c`: bodies that call functions

`k5_sha384_update`, `swap_uint64_t`.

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

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinSha2Sha512

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_sha384_update`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_sha512_update`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_sha384_update_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_k5_sha384_update.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_k5_sha384_update.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_k5_sha384_update.retTy rv⌝

theorem k5_sha384_update_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_sha384_update" ++ prog.globalEnv).lookup "k5_sha512_update" = none)
    (hce0 : enumConst? prog.tags "k5_sha512_update" = none)
    (hcp0 : prog.fnProtos "k5_sha512_update" = some ((PCMFnSpec.handed [(.ptr (.typedef "SHA512_CTX" (.structTy "sha512state"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "SHA512_CTX" (.structTy "sha512state"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "SHA512_CTX" (.structTy "sha512state"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_sha512_update" (PCMFnSpec.handed [(.ptr (.typedef "SHA512_CTX" (.structTy "sha512state"))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "k5_sha384_update" Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_k5_sha384_update (k5_sha384_update_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `swap_uint64_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cshift64`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def swap_uint64_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_swap_uint64_t.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_swap_uint64_t.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_swap_uint64_t.retTy rv⌝

theorem swap_uint64_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "swap_uint64_t" ++ prog.globalEnv).lookup "cshift64" = none)
    (hce0 : enumConst? prog.tags "cshift64" = none)
    (hcp0 : prog.fnProtos "cshift64" = some ((PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.int .u32)] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.int .u32)] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.int .u32)] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cshift64" (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.int .u32)] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "swap_uint64_t" Krb5.LibCryptoBuiltinSha2.Sha512.sourceTU_fn_swap_uint64_t (swap_uint64_t_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinSha2Sha512

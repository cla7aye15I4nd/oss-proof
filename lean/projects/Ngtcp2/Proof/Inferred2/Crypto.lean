import Ngtcp2.Code.lib.«ngtcp2_crypto.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_crypto.c`: bodies that call functions

`ngtcp2_crypto_km_del`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Crypto

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_crypto_km_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_secure_clear`, `ngtcp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_crypto_km_del_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Crypto.sourceTU_fn_ngtcp2_crypto_km_del.params.map (·.ty)
  retTy := Ngtcp2.Crypto.sourceTU_fn_ngtcp2_crypto_km_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Crypto.sourceTU_fn_ngtcp2_crypto_km_del.retTy rv⌝

theorem ngtcp2_crypto_km_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_crypto_km_del" ++ prog.globalEnv).lookup "ngtcp2_secure_clear" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_secure_clear" = none)
    (hcp0 : prog.fnProtos "ngtcp2_secure_clear" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_secure_clear" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "ngtcp2_crypto_km_del" ++ prog.globalEnv).lookup "ngtcp2_mem_free" = none)
    (hce1 : enumConst? prog.tags "ngtcp2_mem_free" = none)
    (hcp1 : prog.fnProtos "ngtcp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_crypto_km") "secret" = some (0, (.typedef "ngtcp2_vec" (.structTy "ngtcp2_vec"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_vec") "len" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_vec") "base" = some (0, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_crypto_km_del" Ngtcp2.Crypto.sourceTU_fn_ngtcp2_crypto_km_del (ngtcp2_crypto_km_del_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Crypto

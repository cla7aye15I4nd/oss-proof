import Krb5.Code.src.lib.crypto.builtin.«hmac.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/hmac.c`: bodies that call functions

`krb5int_hmac`.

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

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinHmac

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_hmac`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_hmac_keyblock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_hmac_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltin.Hmac.sourceTU_fn_krb5int_hmac.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltin.Hmac.sourceTU_fn_krb5int_hmac.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltin.Hmac.sourceTU_fn_krb5int_hmac.retTy rv⌝

theorem krb5int_hmac_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_hmac" ++ prog.globalEnv).lookup "krb5int_hmac_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5int_hmac_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5int_hmac_keyblock" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_hash_provider"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_hash_provider"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_hash_provider"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_hmac_keyblock" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_hash_provider"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_key_st") "keyblock" = some (0, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))) :
    PCMBodyValid prog cfg ext n "krb5int_hmac" Krb5.LibCryptoBuiltin.Hmac.sourceTU_fn_krb5int_hmac (krb5int_hmac_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinHmac

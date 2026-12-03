import Krb5.Code.src.lib.crypto.krb.«s2k_pbkdf2.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/krb/s2k_pbkdf2.c`: bodies that call functions

`krb5int_aes_string_to_key`.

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

namespace Krb5.Proof.Inferred2.LibCryptoKrbS2kPbkdf2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_aes_string_to_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pbkdf2_string_to_key`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_aes_string_to_key_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.S2kPbkdf2.sourceTU_fn_krb5int_aes_string_to_key.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.S2kPbkdf2.sourceTU_fn_krb5int_aes_string_to_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.null, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4096).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4096).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoKrb.S2kPbkdf2.sourceTU_fn_krb5int_aes_string_to_key.retTy rv⌝

theorem krb5int_aes_string_to_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_aes_string_to_key" ++ prog.globalEnv).lookup "pbkdf2_string_to_key" = none)
    (hce0 : enumConst? prog.tags "pbkdf2_string_to_key" = none)
    (hcp0 : prog.fnProtos "pbkdf2_string_to_key" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_keytypes"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.enumTy "deriv_alg" true), (.int .u64)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_keytypes"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.enumTy "deriv_alg" true), (.int .u64)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_keytypes"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.enumTy "deriv_alg" true), (.int .u64)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pbkdf2_string_to_key" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "krb5_keytypes"))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))), (.enumTy "deriv_alg" true), (.int .u64)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hen0 : enumConst? prog.tags "DERIVE_RFC3961" = some 0)
    (hgl0 : (prog.fnStatics "krb5int_aes_string_to_key" ++ prog.globalEnv).lookup "DERIVE_RFC3961" = none) :
    PCMBodyValid prog cfg ext n "krb5int_aes_string_to_key" Krb5.LibCryptoKrb.S2kPbkdf2.sourceTU_fn_krb5int_aes_string_to_key (krb5int_aes_string_to_key_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoKrbS2kPbkdf2

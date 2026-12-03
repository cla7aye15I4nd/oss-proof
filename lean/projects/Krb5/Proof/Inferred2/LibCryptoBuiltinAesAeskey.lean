import Krb5.Code.src.lib.crypto.builtin.aes.«aeskey.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/aes/aeskey.c`: bodies that call functions

`k5_aes_decrypt_key`, `k5_aes_encrypt_key`.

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

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinAesAeskey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_aes_decrypt_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_aes_decrypt_key128`, `aes_decrypt_key192`, `k5_aes_decrypt_key256`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_aes_decrypt_key_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_decrypt_key.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_decrypt_key.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_decrypt_key.retTy rv⌝

theorem k5_aes_decrypt_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_aes_decrypt_key" ++ prog.globalEnv).lookup "k5_aes_decrypt_key128" = none)
    (hce0 : enumConst? prog.tags "k5_aes_decrypt_key128" = none)
    (hcp0 : prog.fnProtos "k5_aes_decrypt_key128" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_decrypt_key128" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "k5_aes_decrypt_key" ++ prog.globalEnv).lookup "aes_decrypt_key192" = none)
    (hce1 : enumConst? prog.tags "aes_decrypt_key192" = none)
    (hcp1 : prog.fnProtos "aes_decrypt_key192" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "aes_decrypt_key192" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "k5_aes_decrypt_key" ++ prog.globalEnv).lookup "k5_aes_decrypt_key256" = none)
    (hce2 : enumConst? prog.tags "k5_aes_decrypt_key256" = none)
    (hcp2 : prog.fnProtos "k5_aes_decrypt_key256" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_decrypt_key256" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2)) :
    PCMBodyValid prog cfg ext n "k5_aes_decrypt_key" Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_decrypt_key (k5_aes_decrypt_key_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_aes_encrypt_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_aes_encrypt_key128`, `aes_encrypt_key192`, `k5_aes_encrypt_key256`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_aes_encrypt_key_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_encrypt_key.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_encrypt_key.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_encrypt_key.retTy rv⌝

theorem k5_aes_encrypt_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_aes_encrypt_key" ++ prog.globalEnv).lookup "k5_aes_encrypt_key128" = none)
    (hce0 : enumConst? prog.tags "k5_aes_encrypt_key128" = none)
    (hcp0 : prog.fnProtos "k5_aes_encrypt_key128" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_encrypt_key128" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "k5_aes_encrypt_key" ++ prog.globalEnv).lookup "aes_encrypt_key192" = none)
    (hce1 : enumConst? prog.tags "aes_encrypt_key192" = none)
    (hcp1 : prog.fnProtos "aes_encrypt_key192" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "aes_encrypt_key192" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "k5_aes_encrypt_key" ++ prog.globalEnv).lookup "k5_aes_encrypt_key256" = none)
    (hce2 : enumConst? prog.tags "k5_aes_encrypt_key256" = none)
    (hcp2 : prog.fnProtos "k5_aes_encrypt_key256" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_encrypt_key256" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P2)) :
    PCMBodyValid prog cfg ext n "k5_aes_encrypt_key" Krb5.LibCryptoBuiltinAes.Aeskey.sourceTU_fn_k5_aes_encrypt_key (k5_aes_encrypt_key_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinAesAeskey

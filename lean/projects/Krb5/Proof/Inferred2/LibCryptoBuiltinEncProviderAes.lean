import Krb5.Code.src.lib.crypto.builtin.enc_provider.«aes.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/enc_provider/aes.c`: bodies that call functions

`aes_key_cleanup`, `expand_dec_key`, `expand_enc_key`.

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

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinEncProviderAes

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aes_key_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `zapfree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aes_key_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_aes_key_cleanup.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_aes_key_cleanup.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1, Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "aes_key_info_cache")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_aes_key_cleanup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem aes_key_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "aes_key_cleanup" ++ prog.globalEnv).lookup "zapfree" = none)
    (hce0 : enumConst? prog.tags "zapfree" = none)
    (hcp0 : prog.fnProtos "zapfree" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "zapfree" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_key_st") "cache" = some (40, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "aes_key_cleanup" Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_aes_key_cleanup (aes_key_cleanup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `expand_dec_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_aes_decrypt_key`, `abort`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def expand_dec_key_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_dec_key.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_dec_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 + 496 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 496) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1, ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 256) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_dec_key.retTy rv⌝

theorem expand_dec_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "expand_dec_key" ++ prog.globalEnv).lookup "k5_aes_decrypt_key" = none)
    (hce0 : enumConst? prog.tags "k5_aes_decrypt_key" = none)
    (hcp0 : prog.fnProtos "k5_aes_decrypt_key" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_decrypt_key" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "expand_dec_key" ++ prog.globalEnv).lookup "abort" = none)
    (hce1 : enumConst? prog.tags "abort" = none)
    (hcp1 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P1).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_key_st") "cache" = some (40, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "aes_key_info_cache") "dec_ctx" = some (256, (.typedef "aes_decrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "c2lean_anon_1") "inf" = some (240, (.typedef "aes_inf" (.anonUnion [("l", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("b", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 4)))]))))
    (hfl3 : fieldLayout? prog.tags (.structTy "krb5_key_st") "keyblock" = some (0, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "expand_dec_key" Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_dec_key (expand_dec_key_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v3, v2, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `expand_enc_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_aes_encrypt_key`, `abort`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def expand_enc_key_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_enc_key.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_enc_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 240) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1, ofIntCast IntKind.i32 (if IntKind.u32.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_enc_key.retTy rv⌝

theorem expand_enc_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "expand_enc_key" ++ prog.globalEnv).lookup "k5_aes_encrypt_key" = none)
    (hce0 : enumConst? prog.tags "k5_aes_encrypt_key" = none)
    (hcp0 : prog.fnProtos "k5_aes_encrypt_key" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_aes_encrypt_key" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "expand_enc_key" ++ prog.globalEnv).lookup "abort" = none)
    (hce1 : enumConst? prog.tags "abort" = none)
    (hcp1 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P1).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_key_st") "cache" = some (40, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "aes_key_info_cache") "enc_ctx" = some (0, (.typedef "aes_encrypt_ctx" (.typedef "aes_crypt_ctx" (.structTy "c2lean_anon_1")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "c2lean_anon_1") "inf" = some (240, (.typedef "aes_inf" (.anonUnion [("l", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("b", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 4)))]))))
    (hfl3 : fieldLayout? prog.tags (.anonUnion [("l", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("b", (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 4)))]) "l" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "krb5_key_st") "keyblock" = some (0, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_keyblock") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "expand_enc_key" Krb5.LibCryptoBuiltinEncProvider.Aes.sourceTU_fn_expand_enc_key (expand_enc_key_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v3, v2, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinEncProviderAes

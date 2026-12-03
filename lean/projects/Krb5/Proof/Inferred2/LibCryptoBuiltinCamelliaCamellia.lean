import Krb5.Code.src.lib.crypto.builtin.camellia.«camellia.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/camellia/camellia.c`: bodies that call functions

`k5_Camellia_Ekeygen`, `krb5int_camellia_dec_blk`, `krb5int_camellia_enc_blk`.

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

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinCamelliaCamellia

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_Camellia_Ekeygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_camellia_setup128`, `k5_camellia_setup192`, `k5_camellia_setup256`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_Camellia_Ekeygen_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_k5_Camellia_Ekeygen.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_k5_Camellia_Ekeygen.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_k5_Camellia_Ekeygen.retTy rv⌝

theorem k5_Camellia_Ekeygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_Camellia_Ekeygen" ++ prog.globalEnv).lookup "k5_camellia_setup128" = none)
    (hce0 : enumConst? prog.tags "k5_camellia_setup128" = none)
    (hcp0 : prog.fnProtos "k5_camellia_setup128" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_camellia_setup128" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_Camellia_Ekeygen" ++ prog.globalEnv).lookup "k5_camellia_setup192" = none)
    (hce1 : enumConst? prog.tags "k5_camellia_setup192" = none)
    (hcp1 : prog.fnProtos "k5_camellia_setup192" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_camellia_setup192" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P1))
    (hcl2 : (prog.fnStatics "k5_Camellia_Ekeygen" ++ prog.globalEnv).lookup "k5_camellia_setup256" = none)
    (hce2 : enumConst? prog.tags "k5_camellia_setup256" = none)
    (hcp2 : prog.fnProtos "k5_camellia_setup256" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_camellia_setup256" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.typedef "u32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false .void P2)) :
    PCMBodyValid prog cfg ext n "k5_Camellia_Ekeygen" Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_k5_Camellia_Ekeygen (k5_Camellia_Ekeygen_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_camellia_dec_blk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_Camellia_DecryptBlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5int_camellia_dec_blk_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_dec_blk.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_dec_blk.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 272) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.1 +       memberBit 0         (if           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array               (some 68)).bitWidth?.isSome =            true then          max 1           (alignofTy tags            ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)))         else          sizeofTy tags           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)))         (max 1          (alignofTy tags           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68))))         ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_dec_blk.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 272) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1)

theorem krb5int_camellia_dec_blk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_camellia_dec_blk" ++ prog.globalEnv).lookup "k5_Camellia_DecryptBlock" = none)
    (hce0 : enumConst? prog.tags "k5_Camellia_DecryptBlock" = none)
    (hcp0 : prog.fnProtos "k5_Camellia_DecryptBlock" = some ((PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_Camellia_DecryptBlock" (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("k_sch", (.array (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (some 68))), ("keybitlen", (.int .i32))]) "keybitlen" = some (272, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5int_camellia_dec_blk" Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_dec_blk (krb5int_camellia_dec_blk_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_camellia_enc_blk`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_Camellia_EncryptBlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5int_camellia_enc_blk_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_enc_blk.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_enc_blk.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 272 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 272) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.2.2.1   (Int64.ofInt    (↑(g.2.2.2.2.2.1 +       memberBit 0         (if           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array               (some 68)).bitWidth?.isSome =            true then          max 1           (alignofTy tags            ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)))         else          sizeofTy tags           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)))         (max 1          (alignofTy tags           ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68))))         ((CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (CTy.int IntKind.u32))).array (some 68)).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_enc_blk.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 272) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1)

theorem krb5int_camellia_enc_blk_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_camellia_enc_blk" ++ prog.globalEnv).lookup "k5_Camellia_EncryptBlock" = none)
    (hce0 : enumConst? prog.tags "k5_Camellia_EncryptBlock" = none)
    (hcp0 : prog.fnProtos "k5_Camellia_EncryptBlock" = some ((PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_Camellia_EncryptBlock" (PCMFnSpec.handed [(.const_ (.int .i32)), (.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u32))), (.ptr (.int .u8))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("k_sch", (.array (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (some 68))), ("keybitlen", (.int .i32))]) "keybitlen" = some (272, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5int_camellia_enc_blk" Krb5.LibCryptoBuiltinCamellia.Camellia.sourceTU_fn_krb5int_camellia_enc_blk (krb5int_camellia_enc_blk_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinCamelliaCamellia

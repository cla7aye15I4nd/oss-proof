import Libssh2.Code.src.«crypt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/crypt.c`: bodies that call functions

`crypt_encrypt`, `crypt_get_length_chacha20_poly`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libssh2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred2.Crypt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `crypt_encrypt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssh2_cipher_crypt`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def crypt_encrypt_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Crypt.sourceTU_fn_crypt_encrypt.params.map (·.ty)
  retTy := Libssh2.Crypt.sourceTU_fn_crypt_encrypt.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "crypt_ctx")) (.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.2.2.2.1 + 16) : Int)), g.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Crypt.sourceTU_fn_crypt_encrypt.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "crypt_ctx")) (.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem crypt_encrypt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "crypt_encrypt" ++ prog.globalEnv).lookup "ssh2_cipher_crypt" = none)
    (hce0 : enumConst? prog.tags "ssh2_cipher_crypt" = none)
    (hcp0 : prog.fnProtos "ssh2_cipher_crypt" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st")))), (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false), (.int .i32), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st")))), (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false), (.int .i32), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st")))), (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false), (.int .i32), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_cipher_crypt" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st")))), (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false), (.int .i32), (.ptr (.int .u8)), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "crypt_ctx") "h" = some (16, (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "crypt_ctx") "algo" = some (8, (.fnPtr (.ptr (.const_ (.typedef "EVP_CIPHER" (.structTy "evp_cipher_st")))) [] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "crypt_ctx") "encrypt" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "crypt_encrypt" Libssh2.Crypt.sourceTU_fn_crypt_encrypt (crypt_encrypt_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, _x5, b6, o6, q, v2, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `crypt_get_length_chacha20_poly`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `chachapoly_get_length`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def crypt_get_length_chacha20_poly_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Crypt.sourceTU_fn_crypt_get_length_chacha20_poly.params.map (·.ty)
  retTy := Libssh2.Crypt.sourceTU_fn_crypt_get_length_chacha20_poly.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "crypt_ctx")) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.2.2.2.2.1 + 28) : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Crypt.sourceTU_fn_crypt_get_length_chacha20_poly.retTy rv⌝ ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "crypt_ctx")) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)))

theorem crypt_get_length_chacha20_poly_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "crypt_get_length_chacha20_poly" ++ prog.globalEnv).lookup "chachapoly_get_length" = none)
    (hce0 : enumConst? prog.tags "chachapoly_get_length" = none)
    (hcp0 : prog.fnProtos "chachapoly_get_length" = some ((PCMFnSpec.handed [(.ptr (.structTy "chachapoly_ctx")), (.ptr (.int .u32)), (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "chachapoly_ctx")), (.ptr (.int .u32)), (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "chachapoly_ctx")), (.ptr (.int .u32)), (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "chachapoly_get_length" (PCMFnSpec.handed [(.ptr (.structTy "chachapoly_ctx")), (.ptr (.int .u32)), (.typedef "libssh2_uint64_t" (.typedef "unsigned long long" (.int .u64))), (.ptr (.const_ (.int .u8))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "crypt_ctx") "chachapoly_ctx" = some (28, (.structTy "chachapoly_ctx"))) :
    PCMBodyValid prog cfg ext n "crypt_get_length_chacha20_poly" Libssh2.Crypt.sourceTU_fn_crypt_get_length_chacha20_poly (crypt_get_length_chacha20_poly_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, b5, o5, b6, o6, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha2
  subst _ha4
  subst _ha5
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Libssh2.Proof.Inferred2.Crypt

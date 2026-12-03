import Krb5.Code.src.lib.crypto.krb.«aead.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/krb/aead.c`: bodies that call functions

`k5_iov_cursor_init`.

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

namespace Krb5.Proof.Inferred2.LibCryptoKrbAead

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_iov_cursor_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `next_iov_to_process`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_iov_cursor_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoKrb.Aead.sourceTU_fn_k5_iov_cursor_init.params.map (·.ty)
  retTy := Krb5.LibCryptoKrb.Aead.sourceTU_fn_k5_iov_cursor_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.1] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "krb5_boolean" (.int .u32)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibCryptoKrb.Aead.sourceTU_fn_k5_iov_cursor_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov")))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "krb5_boolean" (.int .u32)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "size_t" (.int .u64))

theorem k5_iov_cursor_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_iov_cursor_init" ++ prog.globalEnv).lookup "next_iov_to_process" = none)
    (hce0 : enumConst? prog.tags "next_iov_to_process" = none)
    (hcp0 : prog.fnProtos "next_iov_to_process" = some ((PCMFnSpec.handed [(.ptr (.structTy "iov_cursor")), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "iov_cursor")), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "iov_cursor")), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "next_iov_to_process" (PCMFnSpec.handed [(.ptr (.structTy "iov_cursor")), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "iov_cursor") "iov" = some (0, (.ptr (.const_ (.typedef "krb5_crypto_iov" (.structTy "_krb5_crypto_iov"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "iov_cursor") "iov_count" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "iov_cursor") "block_size" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "iov_cursor") "signing" = some (24, (.typedef "krb5_boolean" (.int .u32))))
    (hfl4 : fieldLayout? prog.tags (.structTy "iov_cursor") "in_iov" = some (32, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "iov_cursor") "out_iov" = some (48, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "iov_cursor") "in_pos" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl7 : fieldLayout? prog.tags (.structTy "iov_cursor") "out_pos" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "k5_iov_cursor_init" Krb5.LibCryptoKrb.Aead.sourceTU_fn_k5_iov_cursor_init (k5_iov_cursor_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoKrbAead

import Libssh2.Code.src.«openssl.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/openssl.c`: bodies that call functions

`ssh2_dh_dtor`, `ssh2_dh_init`, `ssh2_dh_key_pair`, `ssh2_dh_secret`, `ssh2_hash_final`,
`ssh2_hmac_cleanup`, `ssh2_hmac_final`, `ssh2_random`.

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

namespace Libssh2.Proof.Inferred2.Openssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_dh_dtor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BN_clear_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_dh_dtor_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_dh_dtor.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_dh_dtor.retTy
  ghost := BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.1 ∗
    P0 g.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_dh_dtor.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))

theorem ssh2_dh_dtor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_dh_dtor" ++ prog.globalEnv).lookup "BN_clear_free" = none)
    (hce0 : enumConst? prog.tags "BN_clear_free" = none)
    (hcp0 : prog.fnProtos "BN_clear_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_clear_free" (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ssh2_dh_dtor" Libssh2.Openssl.sourceTU_fn_ssh2_dh_dtor (ssh2_dh_dtor_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_dh_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BN_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_dh_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_dh_init.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_dh_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) ∗
    P0 g.2.2 []
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_dh_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))

theorem ssh2_dh_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_dh_init" ++ prog.globalEnv).lookup "BN_new" = none)
    (hce0 : enumConst? prog.tags "BN_new" = none)
    (hcp0 : prog.fnProtos "BN_new" = some ((PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_new" (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_dh_init" Libssh2.Openssl.sourceTU_fn_ssh2_dh_init (ssh2_dh_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_dh_key_pair`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `BN_rand`, `BN_mod_exp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_dh_key_pair_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_dh_key_pair.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_dh_key_pair.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ (¬g.2.2.2.2.2.2.2.2.1.toInt ≤ 0 → -2147483648 ≤ g.2.2.2.2.2.2.2.2.1.toInt * 8 ∧ g.2.2.2.2.2.2.2.2.1.toInt * 8 ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32   (BitVec.ofInt 32    ((BitVec.ofInt 32       (BitVec.ofInt 32         ((BitVec.ofInt 32 g.2.2.2.2.2.2.2.2.1.toInt).toInt * (BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt).toInt)).toInt).toInt -     (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toInt)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_dh_key_pair.retTy rv⌝

theorem ssh2_dh_key_pair_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_dh_key_pair" ++ prog.globalEnv).lookup "BN_rand" = none)
    (hce0 : enumConst? prog.tags "BN_rand" = none)
    (hcp0 : prog.fnProtos "BN_rand" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_rand" (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.int .i32), (.int .i32), (.int .i32)] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ssh2_dh_key_pair" ++ prog.globalEnv).lookup "BN_mod_exp" = none)
    (hce1 : enumConst? prog.tags "BN_mod_exp" = none)
    (hcp1 : prog.fnProtos "BN_mod_exp" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BN_mod_exp" (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "ssh2_dh_key_pair" Libssh2.Openssl.sourceTU_fn_ssh2_dh_key_pair (ssh2_dh_key_pair_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, b5, o5, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha5
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_dh_secret`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ssh2_dh_validate`, `BN_mod_exp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_dh_secret_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_dh_secret.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_dh_secret.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_dh_secret.retTy rv⌝

theorem ssh2_dh_secret_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_dh_secret" ++ prog.globalEnv).lookup "ssh2_dh_validate" = none)
    (hce0 : enumConst? prog.tags "ssh2_dh_validate" = none)
    (hcp0 : prog.fnProtos "ssh2_dh_validate" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssh2_dh_validate" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ssh2_dh_secret" ++ prog.globalEnv).lookup "BN_mod_exp" = none)
    (hce1 : enumConst? prog.tags "BN_mod_exp" = none)
    (hcp1 : prog.fnProtos "BN_mod_exp" = some ((PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "BN_mod_exp" (PCMFnSpec.handed [(.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx")))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "ssh2_dh_secret" Libssh2.Openssl.sourceTU_fn_ssh2_dh_secret (ssh2_dh_secret_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0, gc0, gc1⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_hash_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `EVP_DigestFinal_ex`, `EVP_MD_CTX_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_hash_final_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_hash_final.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_hash_final.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null] ∗
    P1 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_hash_final.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))

theorem ssh2_hash_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_hash_final" ++ prog.globalEnv).lookup "EVP_DigestFinal_ex" = none)
    (hce0 : enumConst? prog.tags "EVP_DigestFinal_ex" = none)
    (hcp0 : prog.fnProtos "EVP_DigestFinal_ex" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_DigestFinal_ex" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))), (.ptr (.int .u8)), (.ptr (.int .u32))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ssh2_hash_final" ++ prog.globalEnv).lookup "EVP_MD_CTX_free" = none)
    (hce1 : enumConst? prog.tags "EVP_MD_CTX_free" = none)
    (hcp1 : prog.fnProtos "EVP_MD_CTX_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "EVP_MD_CTX_free" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st")))] false .void P1)) :
    PCMBodyValid prog cfg ext n "ssh2_hash_final" Libssh2.Openssl.sourceTU_fn_ssh2_hash_final (ssh2_hash_final_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_hmac_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `EVP_MAC_CTX_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_hmac_cleanup_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_cleanup.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_cleanup.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_hmac_cleanup.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2.1

theorem ssh2_hmac_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_hmac_cleanup" ++ prog.globalEnv).lookup "EVP_MAC_CTX_free" = none)
    (hce0 : enumConst? prog.tags "EVP_MAC_CTX_free" = none)
    (hcp0 : prog.fnProtos "EVP_MAC_CTX_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_MAC_CTX_free" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ssh2_hmac_cleanup" Libssh2.Openssl.sourceTU_fn_ssh2_hmac_cleanup (ssh2_hmac_cleanup_inferred_spec prog.tags P0) := by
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

/-- `ssh2_hmac_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `EVP_MAC_final`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_hmac_final_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_final.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_final.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null, Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_hmac_final.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2.2.2.2.1

theorem ssh2_hmac_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_hmac_final" ++ prog.globalEnv).lookup "EVP_MAC_final" = none)
    (hce0 : enumConst? prog.tags "EVP_MAC_final" = none)
    (hcp0 : prog.fnProtos "EVP_MAC_final" = some ((PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "EVP_MAC_final" (PCMFnSpec.handed [(.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))), (.ptr (.int .u8)), (.ptr (.typedef "size_t" (.int .u64))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_hmac_final" Libssh2.Openssl.sourceTU_fn_ssh2_hmac_final (ssh2_hmac_final_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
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

/-- `ssh2_random`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `RAND_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ssh2_random_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_random.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_random.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_random.retTy rv⌝

theorem ssh2_random_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ssh2_random" ++ prog.globalEnv).lookup "RAND_bytes" = none)
    (hce0 : enumConst? prog.tags "RAND_bytes" = none)
    (hcp0 : prog.fnProtos "RAND_bytes" = some ((PCMFnSpec.handed [(.ptr (.int .u8)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .u8)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .u8)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "RAND_bytes" (PCMFnSpec.handed [(.ptr (.int .u8)), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ssh2_random" Libssh2.Openssl.sourceTU_fn_ssh2_random (ssh2_random_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Libssh2.Proof.Inferred2.Openssl

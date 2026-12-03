import OpenSSL.Code.crypto.bn.«bn_lib.c»
import OpenSSL.Proof.Inferred.CryptoBnBnLib
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_lib.c`: bodies that call functions

`BN_is_one`, `BN_is_word`, `BN_set_negative`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoBnBnLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_is_one`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BN_abs_is_word`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_is_one_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_one.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_one.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_one.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2)

theorem BN_is_one_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BN_is_one" ++ prog.globalEnv).lookup "BN_abs_is_word" = none)
    (hce0 : enumConst? prog.tags "BN_abs_is_word" = none)
    (hcp0 : prog.fnProtos "BN_abs_is_word" = some ((OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_abs_is_word" (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_is_one" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_one (BN_is_one_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v3, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_is_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BN_abs_is_word`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_is_word_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_word.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_word.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_word.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2.2)

theorem BN_is_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BN_is_word" ++ prog.globalEnv).lookup "BN_abs_is_word" = none)
    (hce0 : enumConst? prog.tags "BN_abs_is_word" = none)
    (hcp0 : prog.fnProtos "BN_abs_is_word" = some ((OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_abs_is_word" (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_abs_is_word_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_is_word" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_word (BN_is_word_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v1, v3, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_set_negative`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BN_is_zero`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_set_negative_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_negative.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_negative.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_negative.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32)

theorem BN_set_negative_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BN_set_negative" ++ prog.globalEnv).lookup "BN_is_zero" = none)
    (hce0 : enumConst? prog.tags "BN_is_zero" = none)
    (hcp0 : prog.fnProtos "BN_is_zero" = some ((OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_is_zero_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_is_zero_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_is_zero_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BN_is_zero" (OpenSSL.Proof.Inferred.CryptoBnBnLib.BN_is_zero_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_set_negative" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_negative (BN_set_negative_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoBnBnLib

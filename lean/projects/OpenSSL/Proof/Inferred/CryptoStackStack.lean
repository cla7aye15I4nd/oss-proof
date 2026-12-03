import OpenSSL.Code.crypto.stack.«stack.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/stack/stack.c`: bodies proved under an inferred footprint

`OPENSSL_sk_is_sorted`, `OPENSSL_sk_num`, `OPENSSL_sk_set_cmp_thunks`,
`OPENSSL_sk_set_copy_thunks`, `OPENSSL_sk_set_thunks`, `OPENSSL_sk_value`, `OPENSSL_sk_zero`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoStackStack

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_is_sorted`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_is_sorted_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_is_sorted.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_is_sorted.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_is_sorted.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OPENSSL_sk_is_sorted_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "sorted" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_is_sorted" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_is_sorted (OPENSSL_sk_is_sorted_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_num.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OPENSSL_sk_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "num" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_num" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_num (OPENSSL_sk_num_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_set_cmp_thunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_set_cmp_thunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_cmp_thunks.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_cmp_thunks.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.typedef "OPENSSL_sk_compfunc" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false)), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_cmp_thunks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.typedef "OPENSSL_sk_compfunc" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false)), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false)

theorem OPENSSL_sk_set_cmp_thunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "cmp_thunk" = some (32, (.fnPtr (.int .i32) [(.typedef "OPENSSL_sk_compfunc" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false)), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_set_cmp_thunks" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_cmp_thunks (OPENSSL_sk_set_cmp_thunks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_set_copy_thunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_set_copy_thunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_copy_thunks.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_copy_thunks.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OPENSSL_sk_copyfunc_thunk" (.fnPtr (.ptr .void) [(.typedef "OPENSSL_sk_copyfunc" (.fnPtr (.ptr .void) [(.ptr (.const_ .void))] false)), (.ptr (.const_ .void))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_copy_thunks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OPENSSL_sk_copyfunc_thunk" (.fnPtr (.ptr .void) [(.typedef "OPENSSL_sk_copyfunc" (.fnPtr (.ptr .void) [(.ptr (.const_ .void))] false)), (.ptr (.const_ .void))] false))

theorem OPENSSL_sk_set_copy_thunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "copy_thunk" = some (48, (.typedef "OPENSSL_sk_copyfunc_thunk" (.fnPtr (.ptr .void) [(.typedef "OPENSSL_sk_copyfunc" (.fnPtr (.ptr .void) [(.ptr (.const_ .void))] false)), (.ptr (.const_ .void))] false)))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_set_copy_thunks" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_copy_thunks (OPENSSL_sk_set_copy_thunks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_set_thunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_set_thunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_thunks.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_thunks.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OPENSSL_sk_freefunc_thunk" (.fnPtr .void [(.typedef "OPENSSL_sk_freefunc" (.fnPtr .void [(.ptr .void)] false)), (.ptr .void)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_thunks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OPENSSL_sk_freefunc_thunk" (.fnPtr .void [(.typedef "OPENSSL_sk_freefunc" (.fnPtr .void [(.ptr .void)] false)), (.ptr .void)] false))

theorem OPENSSL_sk_set_thunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "free_thunk" = some (40, (.typedef "OPENSSL_sk_freefunc_thunk" (.fnPtr .void [(.typedef "OPENSSL_sk_freefunc" (.fnPtr .void [(.ptr .void)] false)), (.ptr .void)] false)))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_set_thunks" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_set_thunks (OPENSSL_sk_set_thunks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_value_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_value.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_value.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ (¬g.2.2.1.toInt < 0 → ¬g.2.2.1.toInt ≥ g.2.2.2.2.2.2.1.toInt → g.2.2.1.toInt.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr (.const_ .void))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr (.const_ .void)) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_value.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr (.const_ .void))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr (.const_ .void)) g.2.2.2.2.2.2.2

theorem OPENSSL_sk_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "num" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "stack_st") "data" = some (8, (.ptr (.ptr (.const_ .void))))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_value" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_value (OPENSSL_sk_value_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_sk_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_sk_zero_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_zero.params.map (·.ty)
  retTy := OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_zero.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_zero.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32)

theorem OPENSSL_sk_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "stack_st") "num" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OPENSSL_sk_zero" OpenSSL.CryptoStack.Stack.sourceTU_fn_OPENSSL_sk_zero (OPENSSL_sk_zero_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoStackStack

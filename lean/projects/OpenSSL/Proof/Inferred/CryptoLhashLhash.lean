import OpenSSL.Code.crypto.lhash.«lhash.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/lhash/lhash.c`: bodies proved under an inferred footprint

`OPENSSL_LH_error`, `OPENSSL_LH_get_down_load`, `OPENSSL_LH_num_items`,
`OPENSSL_LH_set_down_load`, `OPENSSL_LH_set_thunks`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoLhashLhash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_LH_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_LH_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_error.params.map (·.ty)
  retTy := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem OPENSSL_LH_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lhash_st") "error" = some (96, (.int .i32))) :
    PCMBodyValid prog cfg ext n "OPENSSL_LH_error" OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_error (OPENSSL_LH_error_inferred_spec prog.tags) := by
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

/-- `OPENSSL_LH_get_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_LH_get_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_get_down_load.params.map (·.ty)
  retTy := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_get_down_load.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_get_down_load.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem OPENSSL_LH_get_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lhash_st") "down_load" = some (80, (.int .u64))) :
    PCMBodyValid prog cfg ext n "OPENSSL_LH_get_down_load" OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_get_down_load (OPENSSL_LH_get_down_load_inferred_spec prog.tags) := by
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

/-- `OPENSSL_LH_num_items`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_LH_num_items_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_num_items.params.map (·.ty)
  retTy := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_num_items.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_num_items.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem OPENSSL_LH_num_items_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lhash_st") "num_items" = some (88, (.int .u64))) :
    PCMBodyValid prog cfg ext n "OPENSSL_LH_num_items" OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_num_items (OPENSSL_LH_num_items_inferred_spec prog.tags) := by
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

/-- `OPENSSL_LH_set_down_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_LH_set_down_load_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_down_load.params.map (·.ty)
  retTy := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_down_load.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_down_load.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.int .u64)

theorem OPENSSL_LH_set_down_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lhash_st") "down_load" = some (80, (.int .u64))) :
    PCMBodyValid prog cfg ext n "OPENSSL_LH_set_down_load" OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_down_load (OPENSSL_LH_set_down_load_inferred_spec prog.tags) := by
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

/-- `OPENSSL_LH_set_thunks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_LH_set_thunks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_thunks.params.map (·.ty)
  retTy := OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_thunks.retTy
  ghost := BlockId × Nat × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OPENSSL_LH_HASHFUNCTHUNK" (.fnPtr (.int .u64) [(.ptr (.const_ .void)), (.typedef "OPENSSL_LH_HASHFUNC" (.fnPtr (.int .u64) [(.ptr (.const_ .void))] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "OPENSSL_LH_COMPFUNCTHUNK" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "OPENSSL_LH_COMPFUNC" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OPENSSL_LH_DOALL_FUNC_THUNK" (.fnPtr .void [(.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNC" (.fnPtr .void [(.ptr .void)] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OPENSSL_LH_DOALL_FUNCARG_THUNK" (.fnPtr .void [(.ptr .void), (.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNCARG" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_thunks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OPENSSL_LH_HASHFUNCTHUNK" (.fnPtr (.int .u64) [(.ptr (.const_ .void)), (.typedef "OPENSSL_LH_HASHFUNC" (.fnPtr (.int .u64) [(.ptr (.const_ .void))] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "OPENSSL_LH_COMPFUNCTHUNK" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "OPENSSL_LH_COMPFUNC" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "OPENSSL_LH_DOALL_FUNC_THUNK" (.fnPtr .void [(.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNC" (.fnPtr .void [(.ptr .void)] false))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "OPENSSL_LH_DOALL_FUNCARG_THUNK" (.fnPtr .void [(.ptr .void), (.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNCARG" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))] false))

theorem OPENSSL_LH_set_thunks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "lhash_st") "compw" = some (32, (.typedef "OPENSSL_LH_COMPFUNCTHUNK" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "OPENSSL_LH_COMPFUNC" (.fnPtr (.int .i32) [(.ptr (.const_ .void)), (.ptr (.const_ .void))] false))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "lhash_st") "hashw" = some (24, (.typedef "OPENSSL_LH_HASHFUNCTHUNK" (.fnPtr (.int .u64) [(.ptr (.const_ .void)), (.typedef "OPENSSL_LH_HASHFUNC" (.fnPtr (.int .u64) [(.ptr (.const_ .void))] false))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "lhash_st") "daw" = some (40, (.typedef "OPENSSL_LH_DOALL_FUNC_THUNK" (.fnPtr .void [(.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNC" (.fnPtr .void [(.ptr .void)] false))] false))))
    (hfl3 : fieldLayout? prog.tags (.structTy "lhash_st") "daaw" = some (48, (.typedef "OPENSSL_LH_DOALL_FUNCARG_THUNK" (.fnPtr .void [(.ptr .void), (.ptr .void), (.typedef "OPENSSL_LH_DOALL_FUNCARG" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))] false)))) :
    PCMBodyValid prog cfg ext n "OPENSSL_LH_set_thunks" OpenSSL.CryptoLhash.Lhash.sourceTU_fn_OPENSSL_LH_set_thunks (OPENSSL_LH_set_thunks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoLhashLhash

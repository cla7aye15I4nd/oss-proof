import OpenSSL.Code.crypto.bn.«bn_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_lib.c`: bodies proved under an inferred footprint

`BN_GENCB_get_arg`, `BN_abs_is_word`, `BN_get_flags`, `BN_get_params`, `BN_get_word`,
`BN_is_negative`, `BN_is_odd`, `BN_is_zero`, `BN_num_bits_word`, `BN_security_bits`,
`BN_set_flags`, `BN_set_params`, `BN_swap`, `BN_value_one`, `BN_with_flags`, `BN_zero_ex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnBnLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_GENCB_get_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_GENCB_get_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_GENCB_get_arg.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_GENCB_get_arg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_GENCB_get_arg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr .void) g.2.2.2

theorem BN_GENCB_get_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bn_gencb_st") "arg" = some (8, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "BN_GENCB_get_arg" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_GENCB_get_arg (BN_GENCB_get_arg_inferred_spec prog.tags) := by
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

/-- `BN_abs_is_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_abs_is_word_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_abs_is_word.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_abs_is_word.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_abs_is_word.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 0) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.2)

theorem BN_abs_is_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "d" = some (0, (.ptr (.typedef "BN_ULONG" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BN_abs_is_word" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_abs_is_word (BN_abs_is_word_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem BN_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "flags" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_get_flags" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_flags (BN_get_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_get_params_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_params.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_params.retTy
  ghost := BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsTo tags b2 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags b3 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags b4 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_params.retTy rv⌝ ∗
    PointsTo tags b1 0 g.2.1 (.int .i32) (.int .i32 g.2.2.1) ∗
    PointsTo tags b2 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags b3 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags b4 0 g.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem BN_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId}
    (hgv1 : (prog.fnStatics "BN_get_params" ++ prog.globalEnv).lookup "bn_limit_bits" = some (b1, (.int .i32)))
    (hgv2 : (prog.fnStatics "BN_get_params" ++ prog.globalEnv).lookup "bn_limit_bits_high" = some (b2, (.int .i32)))
    (hgv3 : (prog.fnStatics "BN_get_params" ++ prog.globalEnv).lookup "bn_limit_bits_low" = some (b3, (.int .i32)))
    (hgv4 : (prog.fnStatics "BN_get_params" ++ prog.globalEnv).lookup "bn_limit_bits_mont" = some (b4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_get_params" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_params (BN_get_params_inferred_spec prog.tags b1 b2 b3 b4) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0, v1, v2, v3⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_get_word_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_word.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_word.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_word.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2)

theorem BN_get_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "d" = some (0, (.ptr (.typedef "BN_ULONG" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BN_get_word" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_get_word (BN_get_word_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_is_negative`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_is_negative_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_negative.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_negative.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_negative.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BN_is_negative_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_is_negative" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_negative (BN_is_negative_inferred_spec prog.tags) := by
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

/-- `BN_is_odd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_is_odd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_odd.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_odd.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_odd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2)

theorem BN_is_odd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "d" = some (0, (.ptr (.typedef "BN_ULONG" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BN_is_odd" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_odd (BN_is_odd_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_is_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_is_zero_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_zero.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_zero.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_zero.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BN_is_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_is_zero" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_is_zero (BN_is_zero_inferred_spec prog.tags) := by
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

/-- `BN_num_bits_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_num_bits_word_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_num_bits_word.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_num_bits_word.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_num_bits_word.retTy rv⌝

theorem BN_num_bits_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BN_num_bits_word" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_num_bits_word (BN_num_bits_word_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_security_bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_security_bits_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_security_bits.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_security_bits.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_security_bits.retTy rv⌝

theorem BN_security_bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BN_security_bits" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_security_bits (BN_security_bits_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)

theorem BN_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "flags" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_set_flags" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_flags (BN_set_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_set_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_set_params_inferred_spec (tags : TypeEnv) (b4 : BlockId) (b5 : BlockId) (b6 : BlockId) (b7 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_params.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_params.retTy
  ghost := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2.1, .int .i32 g.2.2.1, .int .i32 g.2.2.2]⌝ ∗
    PointsToAny tags b4 0 (.int .i32) ∗
    PointsToAny tags b5 0 (.int .i32) ∗
    PointsToAny tags b6 0 (.int .i32) ∗
    PointsToAny tags b7 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_params.retTy rv⌝ ∗
    PointsToAny tags b4 0 (.int .i32) ∗
    PointsToAny tags b5 0 (.int .i32) ∗
    PointsToAny tags b6 0 (.int .i32) ∗
    PointsToAny tags b7 0 (.int .i32)

theorem BN_set_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId} {b7 : BlockId}
    (hgv4 : (prog.fnStatics "BN_set_params" ++ prog.globalEnv).lookup "bn_limit_bits" = some (b4, (.int .i32)))
    (hgv5 : (prog.fnStatics "BN_set_params" ++ prog.globalEnv).lookup "bn_limit_bits_high" = some (b5, (.int .i32)))
    (hgv6 : (prog.fnStatics "BN_set_params" ++ prog.globalEnv).lookup "bn_limit_bits_low" = some (b6, (.int .i32)))
    (hgv7 : (prog.fnStatics "BN_set_params" ++ prog.globalEnv).lookup "bn_limit_bits_mont" = some (b7, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_set_params" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_set_params (BN_set_params_inferred_spec prog.tags b4 b5 b6 b7) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, _x3⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_swap`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_swap_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_swap.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_swap.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Val × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) g.2.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 12) (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 12) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_swap.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 12) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 20) (.int .i32)

theorem BN_swap_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "flags" = some (20, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "d" = some (0, (.ptr (.typedef "BN_ULONG" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "bignum_st") "dmax" = some (12, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_swap" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_swap (BN_swap_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v2, v3, v4, v5, v0, v6, v7, v8, v9, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_value_one`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_value_one_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_value_one.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_value_one.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_value_one.retTy rv⌝

theorem BN_value_one_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_value_one" ++ prog.globalEnv).lookup "const_one" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_value_one" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_value_one (BN_value_one_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_with_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_with_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_with_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_with_flags.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × Val × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_with_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "BN_ULONG" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.typedef "BN_ULONG" (.int .u64))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2)

theorem BN_with_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "d" = some (0, (.ptr (.typedef "BN_ULONG" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bignum_st") "dmax" = some (12, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "bignum_st") "flags" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_with_flags" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_with_flags (BN_with_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v8, v0, v2, v4, v6, v9⟩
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

/-- `BN_zero_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BN_zero_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_zero_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_zero_ex.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_zero_ex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)

theorem BN_zero_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bignum_st") "neg" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bignum_st") "top" = some (8, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bignum_st") "flags" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BN_zero_ex" OpenSSL.CryptoBn.BnLib.sourceTU_fn_BN_zero_ex (BN_zero_ex_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnBnLib

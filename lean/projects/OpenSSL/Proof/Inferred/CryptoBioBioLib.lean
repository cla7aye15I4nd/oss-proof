import OpenSSL.Code.crypto.bio.«bio_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bio_lib.c`: bodies proved under an inferred footprint

`BIO_clear_flags`, `BIO_get_callback`, `BIO_get_callback_arg`, `BIO_get_callback_ex`,
`BIO_get_data`, `BIO_get_init`, `BIO_get_retry_reason`, `BIO_get_shutdown`, `BIO_method_name`,
`BIO_method_type`, `BIO_next`, `BIO_number_read`, `BIO_number_written`, `BIO_set_callback`,
`BIO_set_callback_arg`, `BIO_set_callback_ex`, `BIO_set_data`, `BIO_set_flags`, `BIO_set_init`,
`BIO_set_next`, `BIO_set_retry_reason`, `BIO_set_shutdown`, `BIO_test_flags`, `ERR_GET_LIB`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBioLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_clear_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)

theorem BIO_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_clear_flags" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_clear_flags (BIO_clear_flags_inferred_spec prog.tags) := by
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

/-- `BIO_get_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false)) g.2.2.2

theorem BIO_get_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "callback" = some (16, (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false)))) :
    PCMBodyValid prog cfg ext n "BIO_get_callback" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback (BIO_get_callback_inferred_spec prog.tags) := by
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

/-- `BIO_get_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_arg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_arg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_arg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem BIO_get_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "cb_arg" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "BIO_get_callback_arg" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_arg (BIO_get_callback_arg_inferred_spec prog.tags) := by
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

/-- `BIO_get_callback_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_callback_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_ex.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_ex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false)) g.2.2.2

theorem BIO_get_callback_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "callback_ex" = some (24, (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false)))) :
    PCMBodyValid prog cfg ext n "BIO_get_callback_ex" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_callback_ex (BIO_get_callback_ex_inferred_spec prog.tags) := by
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

/-- `BIO_get_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_data.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr .void) g.2.2.2

theorem BIO_get_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "BIO_get_data" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_data (BIO_get_data_inferred_spec prog.tags) := by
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

/-- `BIO_get_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_init.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_init.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BIO_get_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "init" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_get_init" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_init (BIO_get_init_inferred_spec prog.tags) := by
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

/-- `BIO_get_retry_reason`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_retry_reason_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_retry_reason.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_retry_reason.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_retry_reason.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BIO_get_retry_reason_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "retry_reason" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_get_retry_reason" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_retry_reason (BIO_get_retry_reason_inferred_spec prog.tags) := by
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

/-- `BIO_get_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_get_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_shutdown.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_shutdown.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_shutdown.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BIO_get_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "shutdown" = some (44, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_get_shutdown" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_get_shutdown (BIO_get_shutdown_inferred_spec prog.tags) := by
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

/-- `BIO_method_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_method_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_name.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2

theorem BIO_method_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "method" = some (8, (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_method_st") "name" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "BIO_method_name" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_name (BIO_method_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_method_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_method_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_type.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem BIO_method_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "method" = some (8, (.ptr (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_method_st") "type" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_method_type" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_method_type (BIO_method_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_next.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "bio_st")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "bio_st")) g.2.2.2

theorem BIO_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "next_bio" = some (72, (.ptr (.structTy "bio_st")))) :
    PCMBodyValid prog cfg ext n "BIO_next" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_next (BIO_next_inferred_spec prog.tags) := by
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

/-- `BIO_number_read`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_number_read_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_read.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_read.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_read.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem BIO_number_read_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "num_read" = some (96, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BIO_number_read" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_read (BIO_number_read_inferred_spec prog.tags) := by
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

/-- `BIO_number_written`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_number_written_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_written.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_written.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_written.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem BIO_number_written_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "num_write" = some (104, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BIO_number_written" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_number_written (BIO_number_written_inferred_spec prog.tags) := by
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

/-- `BIO_set_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false))

theorem BIO_set_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "callback" = some (16, (.typedef "BIO_callback_fn" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.int .i32), (.int .i64), (.int .i64)] false)))) :
    PCMBodyValid prog cfg ext n "BIO_set_callback" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback (BIO_set_callback_inferred_spec prog.tags) := by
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

/-- `BIO_set_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_arg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.int .i8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.ptr (.int .i8))

theorem BIO_set_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "cb_arg" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "BIO_set_callback_arg" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_arg (BIO_set_callback_arg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `BIO_set_callback_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_callback_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_ex.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_ex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false))

theorem BIO_set_callback_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "callback_ex" = some (24, (.typedef "BIO_callback_fn_ex" (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.int .i64), (.int .i32), (.ptr (.typedef "size_t" (.int .u64)))] false)))) :
    PCMBodyValid prog cfg ext n "BIO_set_callback_ex" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_callback_ex (BIO_set_callback_ex_inferred_spec prog.tags) := by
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

/-- `BIO_set_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_data.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr .void)

theorem BIO_set_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "ptr" = some (64, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "BIO_set_data" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_data (BIO_set_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `BIO_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)

theorem BIO_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_set_flags" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_flags (BIO_set_flags_inferred_spec prog.tags) := by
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

/-- `BIO_set_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_init.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_init.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem BIO_set_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "init" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_set_init" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_init (BIO_set_init_inferred_spec prog.tags) := by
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

/-- `BIO_set_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_next.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_next.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.structTy "bio_st"))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_next.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.structTy "bio_st"))

theorem BIO_set_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "next_bio" = some (72, (.ptr (.structTy "bio_st")))) :
    PCMBodyValid prog cfg ext n "BIO_set_next" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_next (BIO_set_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `BIO_set_retry_reason`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_retry_reason_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_retry_reason.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_retry_reason.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 52) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_retry_reason.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 52) (.int .i32)

theorem BIO_set_retry_reason_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "retry_reason" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_set_retry_reason" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_retry_reason (BIO_set_retry_reason_inferred_spec prog.tags) := by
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

/-- `BIO_set_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_set_shutdown_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_shutdown.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_shutdown.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_shutdown.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .i32)

theorem BIO_set_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "shutdown" = some (44, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_set_shutdown" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_set_shutdown (BIO_set_shutdown_inferred_spec prog.tags) := by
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

/-- `BIO_test_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_test_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_test_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_test_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_test_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem BIO_test_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_st") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BIO_test_flags" OpenSSL.CryptoBio.BioLib.sourceTU_fn_BIO_test_flags (BIO_test_flags_inferred_spec prog.tags) := by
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

/-- `ERR_GET_LIB`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_GET_LIB_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioLib.sourceTU_fn_ERR_GET_LIB.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioLib.sourceTU_fn_ERR_GET_LIB.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BioLib.sourceTU_fn_ERR_GET_LIB.retTy rv⌝

theorem ERR_GET_LIB_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_LIB" OpenSSL.CryptoBio.BioLib.sourceTU_fn_ERR_GET_LIB (ERR_GET_LIB_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBioLib

import OpenSSL.Code.crypto.bio.«bio_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bio_meth.c`: bodies proved under an inferred footprint

`BIO_meth_get_callback_ctrl`, `BIO_meth_get_create`, `BIO_meth_get_ctrl`, `BIO_meth_get_destroy`,
`BIO_meth_get_gets`, `BIO_meth_get_puts`, `BIO_meth_get_read`, `BIO_meth_get_read_ex`,
`BIO_meth_get_recvmmsg`, `BIO_meth_get_sendmmsg`, `BIO_meth_get_write`, `BIO_meth_get_write_ex`,
`BIO_meth_set_callback_ctrl`, `BIO_meth_set_create`, `BIO_meth_set_ctrl`, `BIO_meth_set_destroy`,
`BIO_meth_set_gets`, `BIO_meth_set_puts`, `BIO_meth_set_read_ex`, `BIO_meth_set_recvmmsg`,
`BIO_meth_set_sendmmsg`, `BIO_meth_set_write_ex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBioMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_meth_get_callback_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_callback_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_callback_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_callback_ctrl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_callback_ctrl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false) g.2.2.2

theorem BIO_meth_get_callback_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "callback_ctrl" = some (88, (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_callback_ctrl" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_callback_ctrl (BIO_meth_get_callback_ctrl_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_create_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_create.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_create.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_create.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false) g.2.2.2

theorem BIO_meth_get_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "create" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_create" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_create (BIO_meth_get_create_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_ctrl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_ctrl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false) g.2.2.2

theorem BIO_meth_get_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "ctrl" = some (64, (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_ctrl" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_ctrl (BIO_meth_get_ctrl_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_destroy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_destroy.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_destroy.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_destroy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false) g.2.2.2

theorem BIO_meth_get_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "destroy" = some (80, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_destroy" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_destroy (BIO_meth_get_destroy_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_gets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_gets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_gets.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_gets.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_gets.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false) g.2.2.2

theorem BIO_meth_get_gets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bgets" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_gets" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_gets (BIO_meth_get_gets_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_puts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_puts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_puts.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_puts.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_puts.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false) g.2.2.2

theorem BIO_meth_get_puts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bputs" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_puts" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_puts (BIO_meth_get_puts_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_read`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_read_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false) g.2.2.2

theorem BIO_meth_get_read_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bread_old" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_read" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read (BIO_meth_get_read_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_read_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_read_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read_ex.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read_ex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2

theorem BIO_meth_get_read_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bread" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_read_ex" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_read_ex (BIO_meth_get_read_ex_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_recvmmsg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_recvmmsg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_recvmmsg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_recvmmsg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_recvmmsg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2

theorem BIO_meth_get_recvmmsg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "brecvmmsg" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_recvmmsg" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_recvmmsg (BIO_meth_get_recvmmsg_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_sendmmsg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_sendmmsg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_sendmmsg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_sendmmsg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_sendmmsg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2

theorem BIO_meth_get_sendmmsg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bsendmmsg" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_sendmmsg" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_sendmmsg (BIO_meth_get_sendmmsg_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_write`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_write_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false) g.2.2.2

theorem BIO_meth_get_write_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bwrite_old" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_write" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write (BIO_meth_get_write_inferred_spec prog.tags) := by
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

/-- `BIO_meth_get_write_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_get_write_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write_ex.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write_ex.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) g.2.2.2

theorem BIO_meth_get_write_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bwrite" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_get_write_ex" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_get_write_ex (BIO_meth_get_write_ex_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_callback_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_callback_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_callback_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_callback_ctrl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_callback_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false)

theorem BIO_meth_set_callback_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "callback_ctrl" = some (88, (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.typedef "BIO_info_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i32)] false))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_callback_ctrl" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_callback_ctrl (BIO_meth_set_callback_ctrl_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_create_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_create.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_create.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_create.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false)

theorem BIO_meth_set_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "create" = some (72, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_create" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_create (BIO_meth_set_create_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_ctrl.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false)

theorem BIO_meth_set_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "ctrl" = some (64, (.fnPtr (.int .i64) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.int .i32), (.int .i64), (.ptr .void)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_ctrl" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_ctrl (BIO_meth_set_ctrl_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_destroy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_destroy.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_destroy.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_destroy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false)

theorem BIO_meth_set_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "destroy" = some (80, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st")))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_destroy" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_destroy (BIO_meth_set_destroy_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_gets`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_gets_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_gets.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_gets.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_gets.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false)

theorem BIO_meth_set_gets_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bgets" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_gets" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_gets (BIO_meth_set_gets_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_puts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_puts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_puts.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_puts.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_puts.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false)

theorem BIO_meth_set_puts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bputs" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_puts" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_puts (BIO_meth_set_puts_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_read_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_read_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_read_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_read_ex.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_read_ex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false)

theorem BIO_meth_set_read_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bread_old" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.int .i32)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_method_st") "bread" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_read_ex" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_read_ex (BIO_meth_set_read_ex_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_recvmmsg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_recvmmsg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_recvmmsg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_recvmmsg.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_recvmmsg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false)

theorem BIO_meth_set_recvmmsg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "brecvmmsg" = some (104, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_recvmmsg" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_recvmmsg (BIO_meth_set_recvmmsg_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_sendmmsg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_sendmmsg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_sendmmsg.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_sendmmsg.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_sendmmsg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false)

theorem BIO_meth_set_sendmmsg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bsendmmsg" = some (96, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.typedef "BIO_MSG" (.structTy "bio_msg_st"))), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_sendmmsg" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_sendmmsg (BIO_meth_set_sendmmsg_inferred_spec prog.tags) := by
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

/-- `BIO_meth_set_write_ex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIO_meth_set_write_ex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_write_ex.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_write_ex.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_write_ex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false)

theorem BIO_meth_set_write_ex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bio_method_st") "bwrite_old" = some (24, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.int .i32)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bio_method_st") "bwrite" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "BIO" (.structTy "bio_st"))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false))) :
    PCMBodyValid prog cfg ext n "BIO_meth_set_write_ex" OpenSSL.CryptoBio.BioMeth.sourceTU_fn_BIO_meth_set_write_ex (BIO_meth_set_write_ex_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBioMeth

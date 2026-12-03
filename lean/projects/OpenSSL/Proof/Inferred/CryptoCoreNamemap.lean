import OpenSSL.Code.crypto.«core_namemap.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/core_namemap.c`: bodies proved under an inferred footprint

`namemap_hash_word`, `ossl_check_OPENSSL_STRING_freefunc_type`,
`ossl_check_OPENSSL_STRING_sk_type`, `ossl_check_OPENSSL_STRING_type`,
`ossl_check_const_OPENSSL_STRING_sk_type`, `ossl_hash_mix64`, `ossl_htable_namenum_cleanup`,
`ossl_htable_namenum_hash_eq`, `ossl_qnode_hashed`, `ossl_qnode_init`, `ossl_queue_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCoreNamemap

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `namemap_hash_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def namemap_hash_word_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_namemap_hash_word.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_namemap_hash_word.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_namemap_hash_word.retTy rv⌝

theorem namemap_hash_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "namemap_hash_word" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_namemap_hash_word (namemap_hash_word_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OPENSSL_STRING_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_STRING_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_freefunc_type.retTy rv⌝

theorem ossl_check_OPENSSL_STRING_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_STRING_freefunc_type" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_freefunc_type (ossl_check_OPENSSL_STRING_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OPENSSL_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_sk_type.retTy rv⌝

theorem ossl_check_OPENSSL_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_STRING_sk_type" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_sk_type (ossl_check_OPENSSL_STRING_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OPENSSL_STRING_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_STRING_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_type.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_type.retTy rv⌝

theorem ossl_check_OPENSSL_STRING_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_STRING_type" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_OPENSSL_STRING_type (ossl_check_OPENSSL_STRING_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_OPENSSL_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OPENSSL_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_const_OPENSSL_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_const_OPENSSL_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_const_OPENSSL_STRING_sk_type.retTy rv⌝

theorem ossl_check_const_OPENSSL_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OPENSSL_STRING_sk_type" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_check_const_OPENSSL_STRING_sk_type (ossl_check_const_OPENSSL_STRING_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_hash_mix64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_hash_mix64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_hash_mix64.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_hash_mix64.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_hash_mix64.retTy rv⌝

theorem ossl_hash_mix64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_hash_mix64" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_hash_mix64 (ossl_hash_mix64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_htable_namenum_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_htable_namenum_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_cleanup.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_cleanup.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_cleanup.retTy rv⌝

theorem ossl_htable_namenum_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_htable_namenum_cleanup" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_cleanup (ossl_htable_namenum_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_htable_namenum_hash_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_htable_namenum_hash_eq_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_hash_eq.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_hash_eq.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_hash_eq.retTy rv⌝

theorem ossl_htable_namenum_hash_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_htable_namenum_hash_eq" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_htable_namenum_hash_eq (ossl_htable_namenum_hash_eq_inferred_spec prog.tags) := by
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

/-- `ossl_qnode_hashed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qnode_hashed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_hashed.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_hashed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_hashed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))) g.2.2.2

theorem ossl_qnode_hashed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qnode_st") "prev" = some (8, (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_qnode_hashed" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_hashed (ossl_qnode_hashed_inferred_spec prog.tags) := by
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

/-- `ossl_qnode_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_qnode_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_init.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))

theorem ossl_qnode_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_qnode_st") "next" = some (0, (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_qnode_st") "prev" = some (8, (.ptr (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_qnode_init" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_qnode_init (ossl_qnode_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_queue_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_queue_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_init.params.map (·.ty)
  retTy := OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st")))

theorem ossl_queue_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_queue_st") "head" = some (0, (.ptr (.typedef "OSSL_QNODE" (.structTy "ossl_qnode_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_queue_init" OpenSSL.Crypto.CoreNamemap.sourceTU_fn_ossl_queue_init (ossl_queue_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCoreNamemap

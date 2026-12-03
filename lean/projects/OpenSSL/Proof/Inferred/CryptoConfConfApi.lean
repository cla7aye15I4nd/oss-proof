import OpenSSL.Code.crypto.conf.«conf_api.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/conf/conf_api.c`: bodies proved under an inferred footprint

`ossl_check_CONF_VALUE_lh_compfunc_type`, `ossl_check_CONF_VALUE_lh_doallfunc_type`,
`ossl_check_CONF_VALUE_lh_hashfunc_type`, `ossl_check_CONF_VALUE_lh_plain_type`,
`ossl_check_CONF_VALUE_lh_type`, `ossl_check_CONF_VALUE_type`,
`ossl_check_const_CONF_VALUE_lh_plain_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoConfConfApi

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CONF_VALUE_lh_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_lh_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_compfunc_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_lh_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_lh_compfunc_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_compfunc_type (ossl_check_CONF_VALUE_lh_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CONF_VALUE_lh_doallfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_lh_doallfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_doallfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_doallfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_doallfunc_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_lh_doallfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_lh_doallfunc_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_doallfunc_type (ossl_check_CONF_VALUE_lh_doallfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CONF_VALUE_lh_hashfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_lh_hashfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_hashfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_hashfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_hashfunc_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_lh_hashfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_lh_hashfunc_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_hashfunc_type (ossl_check_CONF_VALUE_lh_hashfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CONF_VALUE_lh_plain_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_lh_plain_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_plain_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_plain_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_plain_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_lh_plain_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_lh_plain_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_plain_type (ossl_check_CONF_VALUE_lh_plain_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_CONF_VALUE_lh_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_lh_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_lh_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_lh_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_lh_type (ossl_check_CONF_VALUE_lh_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_CONF_VALUE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CONF_VALUE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_type.retTy rv⌝

theorem ossl_check_CONF_VALUE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CONF_VALUE_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_CONF_VALUE_type (ossl_check_CONF_VALUE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_CONF_VALUE_lh_plain_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_CONF_VALUE_lh_plain_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_const_CONF_VALUE_lh_plain_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_const_CONF_VALUE_lh_plain_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_const_CONF_VALUE_lh_plain_type.retTy rv⌝

theorem ossl_check_const_CONF_VALUE_lh_plain_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_CONF_VALUE_lh_plain_type" OpenSSL.CryptoConf.ConfApi.sourceTU_fn_ossl_check_const_CONF_VALUE_lh_plain_type (ossl_check_const_CONF_VALUE_lh_plain_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoConfConfApi

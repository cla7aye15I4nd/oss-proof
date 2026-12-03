import OpenSSL.Code.crypto.dh.«dh_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dh/dh_meth.c`: bodies proved under an inferred footprint

`DH_meth_get0_app_data`, `DH_meth_get0_name`, `DH_meth_get_bn_mod_exp`,
`DH_meth_get_compute_key`, `DH_meth_get_finish`, `DH_meth_get_flags`, `DH_meth_get_generate_key`,
`DH_meth_get_generate_params`, `DH_meth_get_init`, `DH_meth_set0_app_data`,
`DH_meth_set_bn_mod_exp`, `DH_meth_set_compute_key`, `DH_meth_set_finish`, `DH_meth_set_flags`,
`DH_meth_set_generate_key`, `DH_meth_set_generate_params`, `DH_meth_set_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDhDhMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_meth_get0_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get0_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_app_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_app_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem DH_meth_get0_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "app_data" = some (56, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "DH_meth_get0_app_data" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_app_data (DH_meth_get0_app_data_inferred_spec prog.tags) := by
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

/-- `DH_meth_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem DH_meth_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "name" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "DH_meth_get0_name" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get0_name (DH_meth_get0_name_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_bn_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_bn_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_bn_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_bn_mod_exp.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_bn_mod_exp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false) g.2.2.2

theorem DH_meth_get_bn_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "bn_mod_exp" = some (24, (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_bn_mod_exp" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_bn_mod_exp (DH_meth_get_bn_mod_exp_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_compute_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_compute_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_compute_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_compute_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_compute_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2

theorem DH_meth_get_compute_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "compute_key" = some (16, (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_compute_key" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_compute_key (DH_meth_get_compute_key_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_finish`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_finish_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_finish.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_finish.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_finish.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2

theorem DH_meth_get_finish_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "finish" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_finish" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_finish (DH_meth_get_finish_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem DH_meth_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_flags" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_flags (DH_meth_get_flags_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_generate_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_generate_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2

theorem DH_meth_get_generate_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "generate_key" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_generate_key" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_key (DH_meth_get_generate_key_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_generate_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_generate_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_params.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false) g.2.2.2

theorem DH_meth_get_generate_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "generate_params" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_generate_params" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_generate_params (DH_meth_get_generate_params_inferred_spec prog.tags) := by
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

/-- `DH_meth_get_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_get_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_init.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_init.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false) g.2.2.2

theorem DH_meth_get_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "init" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_get_init" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_get_init (DH_meth_get_init_inferred_spec prog.tags) := by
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

/-- `DH_meth_set0_app_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set0_app_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set0_app_data.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set0_app_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.int .i8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set0_app_data.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.int .i8))

theorem DH_meth_set0_app_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "app_data" = some (56, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "DH_meth_set0_app_data" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set0_app_data (DH_meth_set0_app_data_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_bn_mod_exp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_bn_mod_exp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_bn_mod_exp.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_bn_mod_exp.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_bn_mod_exp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false)

theorem DH_meth_set_bn_mod_exp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "bn_mod_exp" = some (24, (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "DH" (.structTy "dh_st")))), (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_bn_mod_exp" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_bn_mod_exp (DH_meth_set_bn_mod_exp_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_compute_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_compute_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_compute_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_compute_key.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_compute_key.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false)

theorem DH_meth_set_compute_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "compute_key" = some (16, (.fnPtr (.int .i32) [(.ptr (.int .u8)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_compute_key" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_compute_key (DH_meth_set_compute_key_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_finish`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_finish_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_finish.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_finish.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_finish.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)

theorem DH_meth_set_finish_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "finish" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_finish" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_finish (DH_meth_set_finish_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)

theorem DH_meth_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_flags" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_flags (DH_meth_set_flags_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_generate_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_generate_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_key.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_key.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)

theorem DH_meth_set_generate_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "generate_key" = some (8, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_generate_key" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_key (DH_meth_set_generate_key_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_generate_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_generate_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_params.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_params.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_params.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false)

theorem DH_meth_set_generate_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "generate_params" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st"))), (.int .i32), (.int .i32), (.ptr (.typedef "BN_GENCB" (.structTy "bn_gencb_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_generate_params" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_generate_params (DH_meth_set_generate_params_inferred_spec prog.tags) := by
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

/-- `DH_meth_set_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_meth_set_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_init.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_init.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false)

theorem DH_meth_set_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_method") "init" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "DH" (.structTy "dh_st")))] false))) :
    PCMBodyValid prog cfg ext n "DH_meth_set_init" OpenSSL.CryptoDh.DhMeth.sourceTU_fn_DH_meth_set_init (DH_meth_set_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDhDhMeth

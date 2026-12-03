import OpenSSL.Code.crypto.dsa.«dsa_ameth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dsa/dsa_ameth.c`: bodies proved under an inferred footprint

`dsa_missing_parameters`, `dsa_pkey_ctrl`, `dsa_pkey_dirty_cnt`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDsaDsaAmeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dsa_missing_parameters`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dsa_missing_parameters_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_missing_parameters.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_missing_parameters.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "dsa_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_missing_parameters.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "dsa_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2

theorem dsa_missing_parameters_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "pkey" = some (16, (.unionTy "legacy_pkey_st")))
    (hfl1 : fieldLayout? prog.tags (.unionTy "legacy_pkey_st") "dsa" = some (0, (.ptr (.structTy "dsa_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "dsa_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ffc_params_st") "p" = some (0, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ffc_params_st") "q" = some (8, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ffc_params_st") "g" = some (16, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "dsa_missing_parameters" OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_missing_parameters (dsa_missing_parameters_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dsa_pkey_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dsa_pkey_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.int .i32)

theorem dsa_pkey_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "dsa_pkey_ctrl" OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_ctrl (dsa_pkey_ctrl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dsa_pkey_dirty_cnt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dsa_pkey_dirty_cnt_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_dirty_cnt.params.map (·.ty)
  retTy := OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_dirty_cnt.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "dsa_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 184) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_dirty_cnt.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "dsa_st")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 184) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem dsa_pkey_dirty_cnt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "pkey" = some (16, (.unionTy "legacy_pkey_st")))
    (hfl1 : fieldLayout? prog.tags (.unionTy "legacy_pkey_st") "dsa" = some (0, (.ptr (.structTy "dsa_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "dsa_st") "dirty_cnt" = some (184, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "dsa_pkey_dirty_cnt" OpenSSL.CryptoDsa.DsaAmeth.sourceTU_fn_dsa_pkey_dirty_cnt (dsa_pkey_dirty_cnt_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDsaDsaAmeth

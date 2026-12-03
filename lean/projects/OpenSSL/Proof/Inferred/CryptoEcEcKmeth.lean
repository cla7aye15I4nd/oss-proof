import OpenSSL.Code.crypto.ec.«ec_kmeth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec_kmeth.c`: bodies proved under an inferred footprint

`EC_KEY_METHOD_get_compute_key`, `EC_KEY_METHOD_get_init`, `EC_KEY_METHOD_get_keygen`,
`EC_KEY_METHOD_get_sign`, `EC_KEY_METHOD_get_verify`, `EC_KEY_METHOD_set_compute_key`,
`EC_KEY_METHOD_set_init`, `EC_KEY_METHOD_set_keygen`, `EC_KEY_METHOD_set_sign`,
`EC_KEY_METHOD_set_verify`, `EC_KEY_OpenSSL`, `EC_KEY_get_default_method`, `EC_KEY_get_method`,
`EC_KEY_set_default_method`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcKmeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_get_compute_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_get_compute_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_compute_key.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_compute_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_7" (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_compute_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_7" (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false))

theorem EC_KEY_METHOD_get_compute_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "compute_key" = some (72, (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_get_compute_key" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_compute_key (EC_KEY_METHOD_get_compute_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `EC_KEY_METHOD_get_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_get_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_1" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_2" (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_3" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_4" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_5" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_6" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_1" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_2" (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_3" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_4" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_5" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_6" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false))

theorem EC_KEY_METHOD_get_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "init" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "finish" = some (24, (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "copy" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_group" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false)))
    (hfl4 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_private" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_public" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_get_init" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_init (EC_KEY_METHOD_get_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, q, v0, v2, v4, v6, v8, v10⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_get_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_get_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_keygen.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_1" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_keygen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_1" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))

theorem EC_KEY_METHOD_get_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "keygen" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_get_keygen" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_keygen (EC_KEY_METHOD_get_keygen_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `EC_KEY_METHOD_get_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_get_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_sign.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_8" (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_9" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_10" (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_sign.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.2.2.1 (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_8" (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_9" (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_10" (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))

theorem EC_KEY_METHOD_get_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign" = some (80, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign_setup" = some (88, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign_sig" = some (96, (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_get_sign" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_sign (EC_KEY_METHOD_get_sign_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v2, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_get_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_get_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_verify.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_11" (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_12" (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_verify.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "c2lean_fp_11" (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "c2lean_fp_12" (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))

theorem EC_KEY_METHOD_get_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "verify" = some (104, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "verify_sig" = some (112, (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_get_verify" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_get_verify (EC_KEY_METHOD_get_verify_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_set_compute_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_set_compute_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_compute_key.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_compute_key.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_compute_key.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)

theorem EC_KEY_METHOD_set_compute_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "compute_key" = some (72, (.fnPtr (.int .i32) [(.ptr (.ptr (.int .u8))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st")))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_set_compute_key" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_compute_key (EC_KEY_METHOD_set_compute_key_inferred_spec prog.tags) := by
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

/-- `EC_KEY_METHOD_set_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_set_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_init.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_init.retTy
  ghost := BlockId × Nat × Val × Val × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false)

theorem EC_KEY_METHOD_set_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "init" = some (16, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "finish" = some (24, (.fnPtr .void [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "copy" = some (32, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_KEY" (.structTy "ec_key_st"))))] false)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_group" = some (40, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_GROUP" (.structTy "ec_group_st"))))] false)))
    (hfl4 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_private" = some (48, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "set_public" = some (56, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.const_ (.typedef "EC_POINT" (.structTy "ec_point_st"))))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_set_init" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_init (EC_KEY_METHOD_set_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4, _x5, _x6⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_set_keygen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_set_keygen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_keygen.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_keygen.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_keygen.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)

theorem EC_KEY_METHOD_set_keygen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "keygen" = some (64, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_set_keygen" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_keygen (EC_KEY_METHOD_set_keygen_inferred_spec prog.tags) := by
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

/-- `EC_KEY_METHOD_set_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_set_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_sign.retTy
  ghost := BlockId × Nat × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, g.2.2.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_sign.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)

theorem EC_KEY_METHOD_set_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign" = some (80, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.int .u8)), (.ptr (.int .u32)), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign_setup" = some (88, (.fnPtr (.int .i32) [(.ptr (.typedef "EC_KEY" (.structTy "ec_key_st"))), (.ptr (.typedef "BN_CTX" (.structTy "bignum_ctx"))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))] false)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "sign_sig" = some (96, (.fnPtr (.ptr (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st"))) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_set_sign" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_sign (EC_KEY_METHOD_set_sign_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_METHOD_set_verify`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_METHOD_set_verify_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_verify.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_verify.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_verify.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)

theorem EC_KEY_METHOD_set_verify_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "verify" = some (104, (.fnPtr (.int .i32) [(.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_method_st") "verify_sig" = some (112, (.fnPtr (.int .i32) [(.ptr (.const_ (.int .u8))), (.int .i32), (.ptr (.const_ (.typedef "ECDSA_SIG" (.structTy "ECDSA_SIG_st")))), (.ptr (.typedef "EC_KEY" (.structTy "ec_key_st")))] false))) :
    PCMBodyValid prog cfg ext n "EC_KEY_METHOD_set_verify" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_METHOD_set_verify (EC_KEY_METHOD_set_verify_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EC_KEY_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_OpenSSL.retTy rv⌝

theorem EC_KEY_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EC_KEY_OpenSSL" ++ prog.globalEnv).lookup "openssl_ec_key_method" = some (b0, (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st"))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_OpenSSL" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_OpenSSL (EC_KEY_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_get_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get_default_method_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_default_method.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_default_method.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2

theorem EC_KEY_get_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EC_KEY_get_default_method" ++ prog.globalEnv).lookup "default_ec_key_meth" = some (b0, (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get_default_method" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_default_method (EC_KEY_get_default_method_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_get_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_method.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))) g.2.2.2

theorem EC_KEY_get_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get_method" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_get_method (EC_KEY_get_method_inferred_spec prog.tags) := by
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

/-- `EC_KEY_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st"))))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st"))))

theorem EC_KEY_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "EC_KEY_set_default_method" ++ prog.globalEnv).lookup "default_ec_key_meth" = some (b1, (.ptr (.const_ (.typedef "EC_KEY_METHOD" (.structTy "ec_key_method_st")))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_set_default_method" OpenSSL.CryptoEc.EcKmeth.sourceTU_fn_EC_KEY_set_default_method (EC_KEY_set_default_method_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEcKmeth

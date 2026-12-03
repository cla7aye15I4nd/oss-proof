import OpenSSL.Code.crypto.ec.«ec_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec_lib.c`: bodies proved under an inferred footprint

`EC_GROUP_get0_cofactor`, `EC_GROUP_get0_field`, `EC_GROUP_get0_generator`,
`EC_GROUP_get0_order`, `EC_GROUP_get0_seed`, `EC_GROUP_get_asn1_flag`, `EC_GROUP_get_curve_name`,
`EC_GROUP_get_field_type`, `EC_GROUP_get_mont_data`, `EC_GROUP_get_point_conversion_form`,
`EC_GROUP_get_seed_len`, `EC_GROUP_method_of`, `EC_GROUP_set_asn1_flag`,
`EC_GROUP_set_curve_name`, `EC_GROUP_set_point_conversion_form`, `EC_METHOD_get_field_type`,
`EC_POINT_method_of`, `ec_point_is_compat`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_GROUP_get0_cofactor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get0_cofactor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_cofactor.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_cofactor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_cofactor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem EC_GROUP_get0_cofactor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "cofactor" = some (24, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get0_cofactor" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_cofactor (EC_GROUP_get0_cofactor_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get0_field`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get0_field_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_field.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_field.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_field.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem EC_GROUP_get0_field_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "field" = some (64, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get0_field" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_field (EC_GROUP_get0_field_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get0_generator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get0_generator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_generator.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_generator.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_generator.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2

theorem EC_GROUP_get0_generator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "generator" = some (8, (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get0_generator" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_generator (EC_GROUP_get0_generator_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get0_order`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get0_order_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_order.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_order.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_order.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem EC_GROUP_get0_order_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "order" = some (16, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get0_order" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_order (EC_GROUP_get0_order_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get0_seed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get0_seed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_seed.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_seed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.int .u8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_seed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.int .u8)) g.2.2.2

theorem EC_GROUP_get0_seed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "seed" = some (48, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get0_seed" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get0_seed (EC_GROUP_get0_seed_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_asn1_flag`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_asn1_flag_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_asn1_flag.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_asn1_flag.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 36 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 36) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_asn1_flag.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 36) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EC_GROUP_get_asn1_flag_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "asn1_flag" = some (36, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_asn1_flag" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_asn1_flag (EC_GROUP_get_asn1_flag_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_curve_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_curve_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_curve_name.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_curve_name.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_curve_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EC_GROUP_get_curve_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "curve_name" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_curve_name" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_curve_name (EC_GROUP_get_curve_name_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_field_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_field_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_field_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_field_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_field_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem EC_GROUP_get_field_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_method_st") "field_type" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_field_type" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_field_type (EC_GROUP_get_field_type_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_mont_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_mont_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_mont_data.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_mont_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_mont_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st"))) g.2.2.2

theorem EC_GROUP_get_mont_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "mont_data" = some (144, (.ptr (.typedef "BN_MONT_CTX" (.structTy "bn_mont_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_mont_data" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_mont_data (EC_GROUP_get_mont_data_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_point_conversion_form`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_point_conversion_form_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_point_conversion_form.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_point_conversion_form.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.typedef "point_conversion_form_t" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_point_conversion_form.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.typedef "point_conversion_form_t" (.int .u32)) (.int .u32 g.2.2.2)

theorem EC_GROUP_get_point_conversion_form_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "asn1_form" = some (44, (.typedef "point_conversion_form_t" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_point_conversion_form" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_point_conversion_form (EC_GROUP_get_point_conversion_form_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_get_seed_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_get_seed_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_seed_len.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_seed_len.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_seed_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem EC_GROUP_get_seed_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "seed_len" = some (56, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_get_seed_len" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_get_seed_len (EC_GROUP_get_seed_len_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_method_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_method_of_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_method_of.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_method_of.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_method_of.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2

theorem EC_GROUP_method_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_method_of" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_method_of (EC_GROUP_method_of_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_set_asn1_flag`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_set_asn1_flag_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_asn1_flag.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_asn1_flag.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 36 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_asn1_flag.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32)

theorem EC_GROUP_set_asn1_flag_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "asn1_flag" = some (36, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_set_asn1_flag" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_asn1_flag (EC_GROUP_set_asn1_flag_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_set_curve_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_set_curve_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_curve_name.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_curve_name.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 36 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_curve_name.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 36) (.int .i32)

theorem EC_GROUP_set_curve_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "curve_name" = some (32, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_group_st") "asn1_flag" = some (36, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_set_curve_name" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_curve_name (EC_GROUP_set_curve_name_inferred_spec prog.tags) := by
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

/-- `EC_GROUP_set_point_conversion_form`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_GROUP_set_point_conversion_form_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_point_conversion_form.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_point_conversion_form.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.typedef "point_conversion_form_t" (.int .u32))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_point_conversion_form.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.typedef "point_conversion_form_t" (.int .u32))

theorem EC_GROUP_set_point_conversion_form_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "asn1_form" = some (44, (.typedef "point_conversion_form_t" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "EC_GROUP_set_point_conversion_form" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_GROUP_set_point_conversion_form (EC_GROUP_set_point_conversion_form_inferred_spec prog.tags) := by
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

/-- `EC_METHOD_get_field_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_METHOD_get_field_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_METHOD_get_field_type.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_METHOD_get_field_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_METHOD_get_field_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EC_METHOD_get_field_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_method_st") "field_type" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_METHOD_get_field_type" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_METHOD_get_field_type (EC_METHOD_get_field_type_inferred_spec prog.tags) := by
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

/-- `EC_POINT_method_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_POINT_method_of_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_POINT_method_of.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_POINT_method_of.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_POINT_method_of.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2

theorem EC_POINT_method_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_point_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))))) :
    PCMBodyValid prog cfg ext n "EC_POINT_method_of" OpenSSL.CryptoEc.EcLib.sourceTU_fn_EC_POINT_method_of (EC_POINT_method_of_inferred_spec prog.tags) := by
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

/-- `ec_point_is_compat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ec_point_is_compat_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcLib.sourceTU_fn_ec_point_is_compat.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcLib.sourceTU_fn_ec_point_is_compat.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × Val × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcLib.sourceTU_fn_ec_point_is_compat.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)

theorem ec_point_is_compat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_group_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_point_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_group_st") "curve_name" = some (32, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "ec_point_st") "curve_name" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ec_point_is_compat" OpenSSL.CryptoEc.EcLib.sourceTU_fn_ec_point_is_compat (ec_point_is_compat_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v3, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEcLib

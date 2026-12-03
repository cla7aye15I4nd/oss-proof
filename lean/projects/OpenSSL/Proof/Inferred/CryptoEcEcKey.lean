import OpenSSL.Code.crypto.ec.«ec_key.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ec_key.c`: bodies proved under an inferred footprint

`EC_KEY_can_sign`, `EC_KEY_clear_flags`, `EC_KEY_decoded_from_explicit_params`,
`EC_KEY_get0_group`, `EC_KEY_get0_private_key`, `EC_KEY_get0_public_key`, `EC_KEY_get_enc_flags`,
`EC_KEY_get_flags`, `EC_KEY_set_enc_flags`, `EC_KEY_set_flags`, `ossl_ec_key_get0_propq`,
`ossl_ec_key_get_libctx`, `ossl_ec_key_set0_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcKey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_can_sign`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_can_sign_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_can_sign.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_can_sign.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_can_sign.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)

theorem EC_KEY_can_sign_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "group" = some (16, (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_group_st") "meth" = some (0, (.ptr (.const_ (.typedef "EC_METHOD" (.structTy "ec_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ec_method_st") "flags" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_KEY_can_sign" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_can_sign (EC_KEY_can_sign_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_clear_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64))

theorem EC_KEY_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "flags" = some (48, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_st") "dirty_cnt" = some (88, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "EC_KEY_clear_flags" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_clear_flags (EC_KEY_clear_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EC_KEY_decoded_from_explicit_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_decoded_from_explicit_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_decoded_from_explicit_params.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_decoded_from_explicit_params.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_decoded_from_explicit_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem EC_KEY_decoded_from_explicit_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "group" = some (16, (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_group_st") "decoded_from_explicit_params" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_KEY_decoded_from_explicit_params" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_decoded_from_explicit_params (EC_KEY_decoded_from_explicit_params_inferred_spec prog.tags) := by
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

/-- `EC_KEY_get0_group`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get0_group_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_group.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_group.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_group.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))) g.2.2.2

theorem EC_KEY_get0_group_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "group" = some (16, (.ptr (.typedef "EC_GROUP" (.structTy "ec_group_st"))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get0_group" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_group (EC_KEY_get0_group_inferred_spec prog.tags) := by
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

/-- `EC_KEY_get0_private_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get0_private_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_private_key.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_private_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_private_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem EC_KEY_get0_private_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "priv_key" = some (32, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get0_private_key" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_private_key (EC_KEY_get0_private_key_inferred_spec prog.tags) := by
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

/-- `EC_KEY_get0_public_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get0_public_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_public_key.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_public_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_public_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))) g.2.2.2

theorem EC_KEY_get0_public_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "pub_key" = some (24, (.ptr (.typedef "EC_POINT" (.structTy "ec_point_st"))))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get0_public_key" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get0_public_key (EC_KEY_get0_public_key_inferred_spec prog.tags) := by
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

/-- `EC_KEY_get_enc_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get_enc_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_enc_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_enc_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_enc_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem EC_KEY_get_enc_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "enc_flag" = some (40, (.int .u32))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get_enc_flags" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_enc_flags (EC_KEY_get_enc_flags_inferred_spec prog.tags) := by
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

/-- `EC_KEY_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EC_KEY_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "flags" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EC_KEY_get_flags" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_get_flags (EC_KEY_get_flags_inferred_spec prog.tags) := by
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

/-- `EC_KEY_set_enc_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_set_enc_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_enc_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_enc_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_enc_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .u32)

theorem EC_KEY_set_enc_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "enc_flag" = some (40, (.int .u32))) :
    PCMBodyValid prog cfg ext n "EC_KEY_set_enc_flags" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_enc_flags (EC_KEY_set_enc_flags_inferred_spec prog.tags) := by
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

/-- `EC_KEY_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EC_KEY_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.typedef "size_t" (.int .u64))

theorem EC_KEY_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "flags" = some (48, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ec_key_st") "dirty_cnt" = some (88, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "EC_KEY_set_flags" OpenSSL.CryptoEc.EcKey.sourceTU_fn_EC_KEY_set_flags (EC_KEY_set_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ec_key_get0_propq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ec_key_get0_propq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get0_propq.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get0_propq.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get0_propq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem ossl_ec_key_get0_propq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "propq" = some (80, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ossl_ec_key_get0_propq" OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get0_propq (ossl_ec_key_get0_propq_inferred_spec prog.tags) := by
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

/-- `ossl_ec_key_get_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ec_key_get_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_ec_key_get_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "libctx" = some (72, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_ec_key_get_libctx" OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_get_libctx (ossl_ec_key_get_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_ec_key_set0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ec_key_set0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_set0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_set0_libctx.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_set0_libctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))

theorem ossl_ec_key_set0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ec_key_st") "libctx" = some (72, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_ec_key_set0_libctx" OpenSSL.CryptoEc.EcKey.sourceTU_fn_ossl_ec_key_set0_libctx (ossl_ec_key_set0_libctx_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoEcEcKey

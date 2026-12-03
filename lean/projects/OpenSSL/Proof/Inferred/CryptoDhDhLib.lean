import OpenSSL.Code.crypto.dh.«dh_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/dh/dh_lib.c`: bodies proved under an inferred footprint

`DH_clear_flags`, `DH_get0_g`, `DH_get0_key`, `DH_get0_p`, `DH_get0_priv_key`, `DH_get0_pub_key`,
`DH_get0_q`, `DH_get_length`, `DH_set_flags`, `DH_set_length`, `DH_test_flags`,
`ossl_dh_get0_libctx`, `ossl_dh_get0_nid`, `ossl_dh_get0_params`, `ossl_dh_get_method`,
`ossl_dh_set0_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDhDhLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_clear_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 128) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32)

theorem DH_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "flags" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_clear_flags" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_clear_flags (DH_clear_flags_inferred_spec prog.tags) := by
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

/-- `DH_get0_g`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_g_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_g.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_g.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_g.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem DH_get0_g_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ffc_params_st") "g" = some (16, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_g" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_g (DH_get0_g_inferred_spec prog.tags) := by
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

/-- `DH_get0_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.2.2.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))

theorem DH_get0_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "pub_key" = some (112, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dh_st") "priv_key" = some (120, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_key" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_key (DH_get0_key_inferred_spec prog.tags) := by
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

/-- `DH_get0_p`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_p_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_p.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_p.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_p.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem DH_get0_p_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ffc_params_st") "p" = some (0, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_p" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_p (DH_get0_p_inferred_spec prog.tags) := by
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

/-- `DH_get0_priv_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_priv_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_priv_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_priv_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_priv_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem DH_get0_priv_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "priv_key" = some (120, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_priv_key" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_priv_key (DH_get0_priv_key_inferred_spec prog.tags) := by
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

/-- `DH_get0_pub_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_pub_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_pub_key.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_pub_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_pub_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem DH_get0_pub_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "pub_key" = some (112, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_pub_key" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_pub_key (DH_get0_pub_key_inferred_spec prog.tags) := by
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

/-- `DH_get0_q`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get0_q_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_q.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_q.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_q.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))) g.2.2.2

theorem DH_get0_q_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ffc_params_st") "q" = some (8, (.ptr (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "DH_get0_q" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get0_q (DH_get0_q_inferred_spec prog.tags) := by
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

/-- `DH_get_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_get_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get_length.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2)

theorem DH_get_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "length" = some (104, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) :
    PCMBodyValid prog cfg ext n "DH_get_length" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_get_length (DH_get_length_inferred_spec prog.tags) := by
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

/-- `DH_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 128) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32)

theorem DH_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "flags" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_set_flags" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_flags (DH_set_flags_inferred_spec prog.tags) := by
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

/-- `DH_set_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_set_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_length.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_length.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) ∗
    PointsToRW tags g.1 (g.2.1 + 192) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_length.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "size_t" (.int .u64))

theorem DH_set_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "length" = some (104, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dh_st") "dirty_cnt" = some (192, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "DH_set_length" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_set_length (DH_set_length_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DH_test_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DH_test_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_test_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_test_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_test_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem DH_test_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "flags" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "DH_test_flags" OpenSSL.CryptoDh.DhLib.sourceTU_fn_DH_test_flags (DH_test_flags_inferred_spec prog.tags) := by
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

/-- `ossl_dh_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dh_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 168) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_dh_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "libctx" = some (168, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_dh_get0_libctx" OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_libctx (ossl_dh_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_dh_get0_nid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dh_get0_nid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_nid.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_nid.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 60 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_nid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 60) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ossl_dh_get0_nid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ffc_params_st") "nid" = some (52, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ossl_dh_get0_nid" OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_nid (ossl_dh_get0_nid_inferred_spec prog.tags) := by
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

/-- `ossl_dh_get0_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_dh_get0_params_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_params.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_params.retTy rv⌝

theorem ossl_dh_get0_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "params" = some (8, (.typedef "FFC_PARAMS" (.structTy "ffc_params_st")))) :
    PCMBodyValid prog cfg ext n "ossl_dh_get0_params" OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get0_params (ossl_dh_get0_params_inferred_spec prog.tags) := by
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

/-- `ossl_dh_get_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dh_get_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get_method.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.1 (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))) g.2.2.2

theorem ossl_dh_get_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "meth" = some (176, (.ptr (.const_ (.typedef "DH_METHOD" (.structTy "dh_method")))))) :
    PCMBodyValid prog cfg ext n "ossl_dh_get_method" OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_get_method (ossl_dh_get_method_inferred_spec prog.tags) := by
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

/-- `ossl_dh_set0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_dh_set0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_set0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_set0_libctx.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 168 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_set0_libctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))

theorem ossl_dh_set0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "dh_st") "libctx" = some (168, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_dh_set0_libctx" OpenSSL.CryptoDh.DhLib.sourceTU_fn_ossl_dh_set0_libctx (ossl_dh_set0_libctx_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoDhDhLib

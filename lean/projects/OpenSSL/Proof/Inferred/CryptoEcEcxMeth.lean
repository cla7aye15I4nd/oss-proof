import OpenSSL.Code.crypto.ec.«ecx_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/ecx_meth.c`: bodies proved under an inferred footprint

`ecd_ctrl`, `ecd_size25519`, `ecd_size448`, `ecx_bits`, `ecx_cmp_parameters`,
`ecx_pkey_dirty_cnt`, `ecx_security_bits`, `ecx_size`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcEcxMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecd_ctrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecd_ctrl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_ctrl.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_ctrl.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_ctrl.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.int .i32)

theorem ecd_ctrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecd_ctrl" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_ctrl (ecd_ctrl_inferred_spec prog.tags) := by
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

/-- `ecd_size25519`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecd_size25519_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size25519.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size25519.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size25519.retTy rv⌝

theorem ecd_size25519_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecd_size25519" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size25519 (ecd_size25519_inferred_spec prog.tags) := by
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

/-- `ecd_size448`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecd_size448_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size448.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size448.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size448.retTy rv⌝

theorem ecd_size448_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecd_size448" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecd_size448 (ecd_size448_inferred_spec prog.tags) := by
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

/-- `ecx_bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecx_bits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_bits.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_bits.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_bits.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ecx_bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "ameth" = some (8, (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_asn1_method_st") "pkey_id" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ecx_bits" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_bits (ecx_bits_inferred_spec prog.tags) := by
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

/-- `ecx_cmp_parameters`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecx_cmp_parameters_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_cmp_parameters.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_cmp_parameters.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_cmp_parameters.retTy rv⌝

theorem ecx_cmp_parameters_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecx_cmp_parameters" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_cmp_parameters (ecx_cmp_parameters_inferred_spec prog.tags) := by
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

/-- `ecx_pkey_dirty_cnt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecx_pkey_dirty_cnt_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_pkey_dirty_cnt.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_pkey_dirty_cnt.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_pkey_dirty_cnt.retTy rv⌝

theorem ecx_pkey_dirty_cnt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecx_pkey_dirty_cnt" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_pkey_dirty_cnt (ecx_pkey_dirty_cnt_inferred_spec prog.tags) := by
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

/-- `ecx_security_bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecx_security_bits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_security_bits.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_security_bits.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_security_bits.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ecx_security_bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "ameth" = some (8, (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_asn1_method_st") "pkey_id" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ecx_security_bits" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_security_bits (ecx_security_bits_inferred_spec prog.tags) := by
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

/-- `ecx_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ecx_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_size.params.map (·.ty)
  retTy := OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_size.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem ecx_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_st") "ameth" = some (8, (.ptr (.const_ (.typedef "EVP_PKEY_ASN1_METHOD" (.structTy "evp_pkey_asn1_method_st"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_asn1_method_st") "pkey_id" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ecx_size" OpenSSL.CryptoEc.EcxMeth.sourceTU_fn_ecx_size (ecx_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcEcxMeth

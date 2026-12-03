import OpenSSL.Code.crypto.asn1.«tasn_prn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/tasn_prn.c`: bodies proved under an inferred footprint

`ASN1_PCTX_get_cert_flags`, `ASN1_PCTX_get_flags`, `ASN1_PCTX_get_nm_flags`,
`ASN1_PCTX_get_oid_flags`, `ASN1_PCTX_get_str_flags`, `ASN1_PCTX_set_cert_flags`,
`ASN1_PCTX_set_flags`, `ASN1_PCTX_set_nm_flags`, `ASN1_PCTX_set_oid_flags`,
`ASN1_PCTX_set_str_flags`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1TasnPrn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_PCTX_get_cert_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_get_cert_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_cert_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_cert_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_cert_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem ASN1_PCTX_get_cert_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "cert_flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_get_cert_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_cert_flags (ASN1_PCTX_get_cert_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem ASN1_PCTX_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "flags" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_get_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_flags (ASN1_PCTX_get_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_get_nm_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_get_nm_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_nm_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_nm_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_nm_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem ASN1_PCTX_get_nm_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "nm_flags" = some (8, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_get_nm_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_nm_flags (ASN1_PCTX_get_nm_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_get_oid_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_get_oid_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_oid_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_oid_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_oid_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem ASN1_PCTX_get_oid_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "oid_flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_get_oid_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_oid_flags (ASN1_PCTX_get_oid_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_get_str_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_get_str_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_str_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_str_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_str_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem ASN1_PCTX_get_str_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "str_flags" = some (32, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_get_str_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_get_str_flags (ASN1_PCTX_get_str_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_set_cert_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_set_cert_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_cert_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_cert_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_cert_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)

theorem ASN1_PCTX_set_cert_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "cert_flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_set_cert_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_cert_flags (ASN1_PCTX_set_cert_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)

theorem ASN1_PCTX_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "flags" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_set_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_flags (ASN1_PCTX_set_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_set_nm_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_set_nm_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_nm_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_nm_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_nm_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .u64)

theorem ASN1_PCTX_set_nm_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "nm_flags" = some (8, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_set_nm_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_nm_flags (ASN1_PCTX_set_nm_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_set_oid_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_set_oid_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_oid_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_oid_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_oid_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)

theorem ASN1_PCTX_set_oid_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "oid_flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_set_oid_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_oid_flags (ASN1_PCTX_set_oid_flags_inferred_spec prog.tags) := by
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

/-- `ASN1_PCTX_set_str_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_PCTX_set_str_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_str_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_str_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_str_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.int .u64)

theorem ASN1_PCTX_set_str_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_pctx_st") "str_flags" = some (32, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ASN1_PCTX_set_str_flags" OpenSSL.CryptoAsn1.TasnPrn.sourceTU_fn_ASN1_PCTX_set_str_flags (ASN1_PCTX_set_str_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1TasnPrn

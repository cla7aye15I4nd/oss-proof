import OpenSSL.Code.crypto.x509.«x509_set.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_set.c`: bodies proved under an inferred footprint

`X509_SIG_INFO_get`, `X509_SIG_INFO_set`, `X509_get0_extensions`, `X509_get0_notAfter`,
`X509_get0_notBefore`, `X509_get0_tbs_sigalg`, `X509_get0_uids`, `X509_get_X509_PUBKEY`,
`X509_getm_notAfter`, `X509_getm_notBefore`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Set

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_SIG_INFO_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_SIG_INFO_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_get.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem X509_SIG_INFO_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "mdnid" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "pknid" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "secbits" = some (8, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "flags" = some (12, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "X509_SIG_INFO_get" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_get (X509_SIG_INFO_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0, v2, v4, v6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_SIG_INFO_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_SIG_INFO_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_set.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_set.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1, .int .i32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_set.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem X509_SIG_INFO_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "mdnid" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "pknid" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "secbits" = some (8, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "x509_sig_info_st") "flags" = some (12, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "X509_SIG_INFO_set" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_SIG_INFO_set (X509_SIG_INFO_set_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_extensions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem X509_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "extensions" = some (104, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "X509_get0_extensions" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_extensions (X509_get0_extensions_inferred_spec prog.tags) := by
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

/-- `X509_get0_notAfter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_notAfter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notAfter.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notAfter.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notAfter.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_get0_notAfter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "validity" = some (56, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notAfter" = some (8, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get0_notAfter" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notAfter (X509_get0_notAfter_inferred_spec prog.tags) := by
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

/-- `X509_get0_notBefore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_notBefore_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notBefore.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notBefore.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notBefore.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_get0_notBefore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "validity" = some (56, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notBefore" = some (0, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get0_notBefore" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_notBefore (X509_get0_notBefore_inferred_spec prog.tags) := by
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

/-- `X509_get0_tbs_sigalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_get0_tbs_sigalg_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_tbs_sigalg.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_tbs_sigalg.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_tbs_sigalg.retTy rv⌝

theorem X509_get0_tbs_sigalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "signature" = some (32, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_get0_tbs_sigalg" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_tbs_sigalg (X509_get0_tbs_sigalg_inferred_spec prog.tags) := by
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

/-- `X509_get0_uids`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get0_uids_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_uids.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_uids.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_uids.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))

theorem X509_get0_uids_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "issuerUID" = some (88, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "subjectUID" = some (96, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get0_uids" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get0_uids (X509_get0_uids_inferred_spec prog.tags) := by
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

/-- `X509_get_X509_PUBKEY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_get_X509_PUBKEY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get_X509_PUBKEY.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get_X509_PUBKEY.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get_X509_PUBKEY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2

theorem X509_get_X509_PUBKEY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "key" = some (80, (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))))) :
    PCMBodyValid prog cfg ext n "X509_get_X509_PUBKEY" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_get_X509_PUBKEY (X509_get_X509_PUBKEY_inferred_spec prog.tags) := by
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

/-- `X509_getm_notAfter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_getm_notAfter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notAfter.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notAfter.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notAfter.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_getm_notAfter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "validity" = some (56, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notAfter" = some (8, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_getm_notAfter" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notAfter (X509_getm_notAfter_inferred_spec prog.tags) := by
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

/-- `X509_getm_notBefore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_getm_notBefore_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notBefore.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notBefore.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notBefore.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem X509_getm_notBefore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "x509_st") "cert_info" = some (0, (.typedef "X509_CINF" (.structTy "x509_cinf_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "x509_cinf_st") "validity" = some (56, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notBefore" = some (0, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_getm_notBefore" OpenSSL.CryptoX509.X509Set.sourceTU_fn_X509_getm_notBefore (X509_getm_notBefore_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Set

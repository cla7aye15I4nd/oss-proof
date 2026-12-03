import OpenSSL.Code.ssl.record.methods.«tlsany_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/record/methods/tlsany_meth.c`: bodies proved under an inferred footprint

`dtls_any_set_protocol_version`, `tls_any_cipher`, `tls_any_prepare_for_encryption`,
`tls_any_set_protocol_version`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslRecordMethodsTlsanyMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_any_set_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_any_set_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_dtls_any_set_protocol_version.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_dtls_any_set_protocol_version.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_dtls_any_set_protocol_version.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)

theorem dtls_any_set_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "dtls_any_set_protocol_version" OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_dtls_any_set_protocol_version (dtls_any_set_protocol_version_inferred_spec prog.tags) := by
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

/-- `tls_any_cipher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls_any_cipher_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_cipher.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_cipher.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_cipher.retTy rv⌝

theorem tls_any_cipher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tls_any_cipher" OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_cipher (tls_any_cipher_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, _x5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_any_prepare_for_encryption`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tls_any_prepare_for_encryption_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_prepare_for_encryption.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_prepare_for_encryption.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_prepare_for_encryption.retTy rv⌝

theorem tls_any_prepare_for_encryption_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tls_any_prepare_for_encryption" OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_prepare_for_encryption (tls_any_prepare_for_encryption_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_any_set_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_any_set_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_set_protocol_version.params.map (·.ty)
  retTy := OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_set_protocol_version.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 20) (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_set_protocol_version.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .i32)

theorem tls_any_set_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_record_layer_st") "version" = some (20, (.int .i32))) :
    PCMBodyValid prog cfg ext n "tls_any_set_protocol_version" OpenSSL.SslRecordMethods.TlsanyMeth.sourceTU_fn_tls_any_set_protocol_version (tls_any_set_protocol_version_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslRecordMethodsTlsanyMeth

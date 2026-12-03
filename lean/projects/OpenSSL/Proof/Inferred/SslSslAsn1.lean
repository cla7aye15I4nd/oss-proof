import OpenSSL.Code.ssl.«ssl_asn1.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_asn1.c`: bodies proved under an inferred footprint

`SSL_SESSION_ASN1_it`, `ssl_session_oinit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslAsn1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_ASN1_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SSL_SESSION_ASN1_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslAsn1.sourceTU_fn_SSL_SESSION_ASN1_it.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslAsn1.sourceTU_fn_SSL_SESSION_ASN1_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.SslAsn1.sourceTU_fn_SSL_SESSION_ASN1_it.retTy rv⌝

theorem SSL_SESSION_ASN1_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "SSL_SESSION_ASN1_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_ASN1_it" OpenSSL.Ssl.SslAsn1.sourceTU_fn_SSL_SESSION_ASN1_it (SSL_SESSION_ASN1_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_session_oinit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_session_oinit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslAsn1.sourceTU_fn_ssl_session_oinit.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslAsn1.sourceTU_fn_ssl_session_oinit.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslAsn1.sourceTU_fn_ssl_session_oinit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.int .u8)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.int .i64)

theorem ssl_session_oinit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "flags" = some (16, (.int .i64))) :
    PCMBodyValid prog cfg ext n "ssl_session_oinit" OpenSSL.Ssl.SslAsn1.sourceTU_fn_ssl_session_oinit (ssl_session_oinit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslAsn1

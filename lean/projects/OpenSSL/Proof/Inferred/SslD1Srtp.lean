import OpenSSL.Code.ssl.«d1_srtp.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/d1_srtp.c`: bodies proved under an inferred footprint

`SSL_get_selected_srtp_profile`, `SSL_get_srtp_profiles`,
`ossl_check_SRTP_PROTECTION_PROFILE_sk_type`, `ossl_check_SRTP_PROTECTION_PROFILE_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslD1Srtp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_get_selected_srtp_profile`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_selected_srtp_profile_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_selected_srtp_profile.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_selected_srtp_profile.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3496 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3496) g.2.2.1 (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_selected_srtp_profile.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3496) g.2.2.1 (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st"))) g.2.2.2.2

theorem SSL_get_selected_srtp_profile_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "srtp_profile" = some (3496, (.ptr (.typedef "SRTP_PROTECTION_PROFILE" (.structTy "srtp_protection_profile_st"))))) :
    PCMBodyValid prog cfg ext n "SSL_get_selected_srtp_profile" OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_selected_srtp_profile (SSL_get_selected_srtp_profile_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_get_srtp_profiles`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_get_srtp_profiles_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_srtp_profiles.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_srtp_profiles.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3488 < ptrDiffLimit ∧ g.2.2.2.1 + 1032 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3488) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 1032) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE")) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_srtp_profiles.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 3488) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE")) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 1032) g.2.2.2.2.1 (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE")) g.2.2.2.2.2.2.2

theorem SSL_get_srtp_profiles_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "srtp_profiles" = some (3488, (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_st") "ctx" = some (8, (.ptr (.typedef "SSL_CTX" (.structTy "ssl_ctx_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl_ctx_st") "srtp_profiles" = some (1032, (.ptr (.structTy "stack_st_SRTP_PROTECTION_PROFILE")))) :
    PCMBodyValid prog cfg ext n "SSL_get_srtp_profiles" OpenSSL.Ssl.D1Srtp.sourceTU_fn_SSL_get_srtp_profiles (SSL_get_srtp_profiles_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_SRTP_PROTECTION_PROFILE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SRTP_PROTECTION_PROFILE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_sk_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_sk_type.retTy rv⌝

theorem ossl_check_SRTP_PROTECTION_PROFILE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SRTP_PROTECTION_PROFILE_sk_type" OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_sk_type (ossl_check_SRTP_PROTECTION_PROFILE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_SRTP_PROTECTION_PROFILE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_SRTP_PROTECTION_PROFILE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_type.params.map (·.ty)
  retTy := OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_type.retTy rv⌝

theorem ossl_check_SRTP_PROTECTION_PROFILE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_SRTP_PROTECTION_PROFILE_type" OpenSSL.Ssl.D1Srtp.sourceTU_fn_ossl_check_SRTP_PROTECTION_PROFILE_type (ossl_check_SRTP_PROTECTION_PROFILE_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslD1Srtp

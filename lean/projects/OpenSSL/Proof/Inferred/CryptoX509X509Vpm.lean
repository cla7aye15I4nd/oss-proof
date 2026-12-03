import OpenSSL.Code.crypto.x509.«x509_vpm.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_vpm.c`: bodies proved under an inferred footprint

`X509_VERIFY_PARAM_clear_flags`, `X509_VERIFY_PARAM_get0_name`,
`X509_VERIFY_PARAM_get0_peername`, `X509_VERIFY_PARAM_get_auth_level`,
`X509_VERIFY_PARAM_get_depth`, `X509_VERIFY_PARAM_get_flags`, `X509_VERIFY_PARAM_get_hostflags`,
`X509_VERIFY_PARAM_get_inh_flags`, `X509_VERIFY_PARAM_get_purpose`, `X509_VERIFY_PARAM_get_time`,
`X509_VERIFY_PARAM_set1_host_input_validation`, `X509_VERIFY_PARAM_set1_ip_input_validation`,
`X509_VERIFY_PARAM_set1_rfc822_input_validation`,
`X509_VERIFY_PARAM_set1_smtputf8_input_validation`, `X509_VERIFY_PARAM_set_auth_level`,
`X509_VERIFY_PARAM_set_depth`, `X509_VERIFY_PARAM_set_flags`, `X509_VERIFY_PARAM_set_hostflags`,
`X509_VERIFY_PARAM_set_inh_flags`, `X509_VERIFY_PARAM_set_time`,
`ossl_check_X509_VERIFY_PARAM_compfunc_type`, `ossl_check_X509_VERIFY_PARAM_freefunc_type`,
`ossl_check_X509_VERIFY_PARAM_sk_type`, `ossl_check_X509_VERIFY_PARAM_type`,
`ossl_check_const_X509_VERIFY_PARAM_sk_type`, `ossl_x509_verify_param_set_time_posix`,
`validate_ip_name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Vpm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_VERIFY_PARAM_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_clear_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)

theorem X509_VERIFY_PARAM_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_clear_flags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_clear_flags (X509_VERIFY_PARAM_clear_flags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get0_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get0_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem X509_VERIFY_PARAM_get0_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "name" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get0_name" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_name (X509_VERIFY_PARAM_get0_name_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get0_peername`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get0_peername_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_peername.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_peername.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_peername.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem X509_VERIFY_PARAM_get0_peername_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "peername" = some (128, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get0_peername" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get0_peername (X509_VERIFY_PARAM_get0_peername_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_auth_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_auth_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_auth_level.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_auth_level.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_auth_level.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_VERIFY_PARAM_get_auth_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "auth_level" = some (44, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_auth_level" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_auth_level (X509_VERIFY_PARAM_get_auth_level_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_depth.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_depth.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_depth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_VERIFY_PARAM_get_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "depth" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_depth" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_depth (X509_VERIFY_PARAM_get_depth_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem X509_VERIFY_PARAM_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_flags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_flags (X509_VERIFY_PARAM_get_flags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_hostflags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_hostflags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_hostflags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_hostflags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_hostflags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem X509_VERIFY_PARAM_get_hostflags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "hostflags" = some (120, (.int .u32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_hostflags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_hostflags (X509_VERIFY_PARAM_get_hostflags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_inh_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_inh_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_inh_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_inh_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_inh_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem X509_VERIFY_PARAM_get_inh_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "inh_flags" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_inh_flags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_inh_flags (X509_VERIFY_PARAM_get_inh_flags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_purpose`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_purpose_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_purpose.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_purpose.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_purpose.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem X509_VERIFY_PARAM_get_purpose_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "purpose" = some (32, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_purpose" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_purpose (X509_VERIFY_PARAM_get_purpose_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_get_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_get_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_time.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_time.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_time.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2)

theorem X509_VERIFY_PARAM_get_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "check_time" = some (8, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_get_time" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_get_time (X509_VERIFY_PARAM_get_time_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set1_host_input_validation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set1_host_input_validation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_host_input_validation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_host_input_validation.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_host_input_validation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)

theorem X509_VERIFY_PARAM_set1_host_input_validation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "validate_host" = some (64, (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set1_host_input_validation" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_host_input_validation (X509_VERIFY_PARAM_set1_host_input_validation_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set1_ip_input_validation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set1_ip_input_validation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_ip_input_validation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_ip_input_validation.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_ip_input_validation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false)

theorem X509_VERIFY_PARAM_set1_ip_input_validation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "validate_ip" = some (80, (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set1_ip_input_validation" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_ip_input_validation (X509_VERIFY_PARAM_set1_ip_input_validation_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set1_rfc822_input_validation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set1_rfc822_input_validation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_rfc822_input_validation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_rfc822_input_validation.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_rfc822_input_validation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)

theorem X509_VERIFY_PARAM_set1_rfc822_input_validation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "validate_rfc822" = some (96, (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set1_rfc822_input_validation" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_rfc822_input_validation (X509_VERIFY_PARAM_set1_rfc822_input_validation_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set1_smtputf8_input_validation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set1_smtputf8_input_validation_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_smtputf8_input_validation.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_smtputf8_input_validation.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_smtputf8_input_validation.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false)

theorem X509_VERIFY_PARAM_set1_smtputf8_input_validation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "validate_smtputf8" = some (112, (.fnPtr (.int .i32) [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64))] false))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set1_smtputf8_input_validation" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set1_smtputf8_input_validation (X509_VERIFY_PARAM_set1_smtputf8_input_validation_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_auth_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_auth_level_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_auth_level.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_auth_level.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_auth_level.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .i32)

theorem X509_VERIFY_PARAM_set_auth_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "auth_level" = some (44, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_auth_level" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_auth_level (X509_VERIFY_PARAM_set_auth_level_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_depth.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_depth.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_depth.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem X509_VERIFY_PARAM_set_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "depth" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_depth" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_depth (X509_VERIFY_PARAM_set_depth_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_flags.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)

theorem X509_VERIFY_PARAM_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_flags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_flags (X509_VERIFY_PARAM_set_flags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_hostflags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_hostflags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_hostflags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_hostflags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_hostflags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.int .u32)

theorem X509_VERIFY_PARAM_set_hostflags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "hostflags" = some (120, (.int .u32))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_hostflags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_hostflags (X509_VERIFY_PARAM_set_hostflags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_inh_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_inh_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_inh_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_inh_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_inh_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem X509_VERIFY_PARAM_set_inh_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "inh_flags" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_inh_flags" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_inh_flags (X509_VERIFY_PARAM_set_inh_flags_inferred_spec prog.tags) := by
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

/-- `X509_VERIFY_PARAM_set_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_VERIFY_PARAM_set_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_time.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_time.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_time.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)

theorem X509_VERIFY_PARAM_set_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "check_time" = some (8, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "X509_VERIFY_PARAM_set_time" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_X509_VERIFY_PARAM_set_time (X509_VERIFY_PARAM_set_time_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_VERIFY_PARAM_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_VERIFY_PARAM_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_compfunc_type.retTy rv⌝

theorem ossl_check_X509_VERIFY_PARAM_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_VERIFY_PARAM_compfunc_type" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_compfunc_type (ossl_check_X509_VERIFY_PARAM_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_VERIFY_PARAM_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_VERIFY_PARAM_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_freefunc_type.retTy rv⌝

theorem ossl_check_X509_VERIFY_PARAM_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_VERIFY_PARAM_freefunc_type" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_freefunc_type (ossl_check_X509_VERIFY_PARAM_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_VERIFY_PARAM_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_VERIFY_PARAM_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_sk_type.retTy rv⌝

theorem ossl_check_X509_VERIFY_PARAM_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_VERIFY_PARAM_sk_type" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_sk_type (ossl_check_X509_VERIFY_PARAM_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_VERIFY_PARAM_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_VERIFY_PARAM_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_type.retTy rv⌝

theorem ossl_check_X509_VERIFY_PARAM_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_VERIFY_PARAM_type" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_X509_VERIFY_PARAM_type (ossl_check_X509_VERIFY_PARAM_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_VERIFY_PARAM_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_VERIFY_PARAM_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_const_X509_VERIFY_PARAM_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_const_X509_VERIFY_PARAM_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_const_X509_VERIFY_PARAM_sk_type.retTy rv⌝

theorem ossl_check_const_X509_VERIFY_PARAM_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_VERIFY_PARAM_sk_type" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_check_const_X509_VERIFY_PARAM_sk_type (ossl_check_const_X509_VERIFY_PARAM_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_x509_verify_param_set_time_posix`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_x509_verify_param_set_time_posix_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_x509_verify_param_set_time_posix.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_x509_verify_param_set_time_posix.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_x509_verify_param_set_time_posix.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.int .u64)

theorem ossl_x509_verify_param_set_time_posix_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "check_time" = some (8, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_VERIFY_PARAM_st") "flags" = some (24, (.int .u64))) :
    PCMBodyValid prog cfg ext n "ossl_x509_verify_param_set_time_posix" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_ossl_x509_verify_param_set_time_posix (ossl_x509_verify_param_set_time_posix_inferred_spec prog.tags) := by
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

/-- `validate_ip_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def validate_ip_name_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_validate_ip_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_validate_ip_name.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_validate_ip_name.retTy rv⌝

theorem validate_ip_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "validate_ip_name" OpenSSL.CryptoX509.X509Vpm.sourceTU_fn_validate_ip_name (validate_ip_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Vpm

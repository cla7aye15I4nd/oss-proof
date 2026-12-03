import OpenSSL.Code.crypto.conf.«conf_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/conf/conf_lib.c`: bodies proved under an inferred footprint

`CONF_set_default_method`, `NCONF_get0_libctx`, `OPENSSL_INIT_set_config_file_flags`,
`default_to_int`, `ossl_check_OPENSSL_CSTRING_compfunc_type`,
`ossl_check_OPENSSL_CSTRING_sk_type`, `ossl_check_OPENSSL_CSTRING_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoConfConfLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CONF_set_default_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CONF_set_default_method_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_CONF_set_default_method.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_CONF_set_default_method.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.typedef "CONF_METHOD" (.structTy "conf_method_st")))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_CONF_set_default_method.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.typedef "CONF_METHOD" (.structTy "conf_method_st")))

theorem CONF_set_default_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "CONF_set_default_method" ++ prog.globalEnv).lookup "default_CONF_method" = some (b1, (.ptr (.typedef "CONF_METHOD" (.structTy "conf_method_st"))))) :
    PCMBodyValid prog cfg ext n "CONF_set_default_method" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_CONF_set_default_method (CONF_set_default_method_inferred_spec prog.tags b1) := by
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

/-- `NCONF_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def NCONF_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_NCONF_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_NCONF_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_NCONF_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem NCONF_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "conf_st") "libctx" = some (40, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "NCONF_get0_libctx" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_NCONF_get0_libctx (NCONF_get0_libctx_inferred_spec prog.tags) := by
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

/-- `OPENSSL_INIT_set_config_file_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OPENSSL_INIT_set_config_file_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_OPENSSL_INIT_set_config_file_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_OPENSSL_INIT_set_config_file_flags.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_OPENSSL_INIT_set_config_file_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u64)

theorem OPENSSL_INIT_set_config_file_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_init_settings_st") "flags" = some (16, (.int .u64))) :
    PCMBodyValid prog cfg ext n "OPENSSL_INIT_set_config_file_flags" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_OPENSSL_INIT_set_config_file_flags (OPENSSL_INIT_set_config_file_flags_inferred_spec prog.tags) := by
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

/-- `default_to_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def default_to_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_default_to_int.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_default_to_int.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i8 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_default_to_int.retTy rv⌝

theorem default_to_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "default_to_int" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_default_to_int (default_to_int_inferred_spec prog.tags) := by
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

/-- `ossl_check_OPENSSL_CSTRING_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_CSTRING_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_compfunc_type.retTy rv⌝

theorem ossl_check_OPENSSL_CSTRING_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_CSTRING_compfunc_type" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_compfunc_type (ossl_check_OPENSSL_CSTRING_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OPENSSL_CSTRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_CSTRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_sk_type.retTy rv⌝

theorem ossl_check_OPENSSL_CSTRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_CSTRING_sk_type" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_sk_type (ossl_check_OPENSSL_CSTRING_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OPENSSL_CSTRING_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OPENSSL_CSTRING_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_type.params.map (·.ty)
  retTy := OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_type.retTy rv⌝

theorem ossl_check_OPENSSL_CSTRING_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OPENSSL_CSTRING_type" OpenSSL.CryptoConf.ConfLib.sourceTU_fn_ossl_check_OPENSSL_CSTRING_type (ossl_check_OPENSSL_CSTRING_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoConfConfLib

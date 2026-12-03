import OpenSSL.Code.ssl.«ssl_conf.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/ssl_conf.c`: bodies proved under an inferred footprint

`SSL_CONF_CTX_clear_flags`, `SSL_CONF_CTX_set_flags`, `ssl_conf_cmd_allowed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslSslConf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_CONF_CTX_clear_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CONF_CTX_clear_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_clear_flags.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_clear_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_clear_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32)

theorem SSL_CONF_CTX_clear_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_conf_ctx_st") "flags" = some (0, (.int .u32))) :
    PCMBodyValid prog cfg ext n "SSL_CONF_CTX_clear_flags" OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_clear_flags (SSL_CONF_CTX_clear_flags_inferred_spec prog.tags) := by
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

/-- `SSL_CONF_CTX_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_CONF_CTX_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_set_flags.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32)

theorem SSL_CONF_CTX_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_conf_ctx_st") "flags" = some (0, (.int .u32))) :
    PCMBodyValid prog cfg ext n "SSL_CONF_CTX_set_flags" OpenSSL.Ssl.SslConf.sourceTU_fn_SSL_CONF_CTX_set_flags (SSL_CONF_CTX_set_flags_inferred_spec prog.tags) := by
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

/-- `ssl_conf_cmd_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_conf_cmd_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.SslConf.sourceTU_fn_ssl_conf_cmd_allowed.params.map (·.ty)
  retTy := OpenSSL.Ssl.SslConf.sourceTU_fn_ssl_conf_cmd_allowed.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.SslConf.sourceTU_fn_ssl_conf_cmd_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.int .u16) (.int .u16 g.2.2.2.2.2.2)

theorem ssl_conf_cmd_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("cmd", (.fnPtr (.int .i32) [(.ptr (.typedef "SSL_CONF_CTX" (.structTy "ssl_conf_ctx_st"))), (.ptr (.const_ (.int .i8)))] false)), ("str_file", (.ptr (.const_ (.int .i8)))), ("str_cmdline", (.ptr (.const_ (.int .i8)))), ("flags", (.int .u16)), ("value_type", (.int .u16))]) "flags" = some (24, (.int .u16)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_conf_ctx_st") "flags" = some (0, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ssl_conf_cmd_allowed" OpenSSL.Ssl.SslConf.sourceTU_fn_ssl_conf_cmd_allowed (ssl_conf_cmd_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslSslConf

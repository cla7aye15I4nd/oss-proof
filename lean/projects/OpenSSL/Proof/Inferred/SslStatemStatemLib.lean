import OpenSSL.Code.ssl.statem.«statem_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem_lib.c`: bodies proved under an inferred footprint

`should_skip_hello_request`, `ssl_set_version_bound`, `ssl_version_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemStatemLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `should_skip_hello_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def should_skip_hello_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemLib.sourceTU_fn_should_skip_hello_request.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemLib.sourceTU_fn_should_skip_hello_request.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemLib.sourceTU_fn_should_skip_hello_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)

theorem should_skip_hello_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "version" = some (72, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_method_st") "version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "should_skip_hello_request" OpenSSL.SslStatem.StatemLib.sourceTU_fn_should_skip_hello_request (should_skip_hello_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v4, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_set_version_bound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_set_version_bound_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_set_version_bound.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_set_version_bound.retTy
  ghost := BitVec 32 × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_set_version_bound.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.int .i32)

theorem ssl_set_version_bound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_set_version_bound" OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_set_version_bound (ssl_set_version_bound_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_version_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_version_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_version_cmp.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_version_cmp.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_version_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 216) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)

theorem ssl_version_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ssl_version_cmp" OpenSSL.SslStatem.StatemLib.sourceTU_fn_ssl_version_cmp (ssl_version_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, q, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemStatemLib

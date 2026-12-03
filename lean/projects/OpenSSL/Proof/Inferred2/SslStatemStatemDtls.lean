import OpenSSL.Code.ssl.statem.«statem_dtls.c»
import OpenSSL.Proof.Inferred.SslStatemStatemLib
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/statem_dtls.c`: bodies that call functions

`dtls_should_skip_hello_request`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.SslStatemStatemDtls

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_should_skip_hello_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ssl_version_cmp`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def dtls_should_skip_hello_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_should_skip_hello_request.params.map (·.ty)
  retTy := OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_should_skip_hello_request.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 + 216 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_should_skip_hello_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 216) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "ssl3_enc_method"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2)

theorem dtls_should_skip_hello_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "dtls_should_skip_hello_request" ++ prog.globalEnv).lookup "ssl_version_cmp" = none)
    (hce0 : enumConst? prog.tags "ssl_version_cmp" = none)
    (hcp0 : prog.fnProtos "ssl_version_cmp" = some ((OpenSSL.Proof.Inferred.SslStatemStatemLib.ssl_version_cmp_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.SslStatemStatemLib.ssl_version_cmp_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.SslStatemStatemLib.ssl_version_cmp_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ssl_version_cmp" (OpenSSL.Proof.Inferred.SslStatemStatemLib.ssl_version_cmp_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "ssl" = some (0, (.structTy "ssl_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_st") "method" = some (24, (.ptr (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ssl_method_st") "ssl3_enc" = some (216, (.ptr (.const_ (.structTy "ssl3_enc_method")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ssl3_enc_method") "enc_flags" = some (80, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "version" = some (72, (.int .i32)))
    (hfl5 : fieldLayout? prog.tags (.structTy "ssl_method_st") "version" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "dtls_should_skip_hello_request" OpenSSL.SslStatem.StatemDtls.sourceTU_fn_dtls_should_skip_hello_request (dtls_should_skip_hello_request_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v4, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.SslStatemStatemDtls

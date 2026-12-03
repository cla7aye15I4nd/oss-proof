import Libssh2.Code.src.«openssl.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/openssl.c`: bodies proved under an inferred footprint

`ERR_GET_LIB`, `ERR_GET_REASON`, `ssh2_hmac_ctx_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred.Openssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_LIB`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_GET_LIB_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ERR_GET_LIB.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ERR_GET_LIB.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ERR_GET_LIB.retTy rv⌝

theorem ERR_GET_LIB_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_LIB" Libssh2.Openssl.sourceTU_fn_ERR_GET_LIB (ERR_GET_LIB_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_REASON`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_GET_REASON_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ERR_GET_REASON.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ERR_GET_REASON.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ERR_GET_REASON.retTy rv⌝

theorem ERR_GET_REASON_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_REASON" Libssh2.Openssl.sourceTU_fn_ERR_GET_REASON (ERR_GET_REASON_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssh2_hmac_ctx_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssh2_hmac_ctx_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_ctx_init.params.map (·.ty)
  retTy := Libssh2.Openssl.sourceTU_fn_ssh2_hmac_ctx_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Libssh2.Openssl.sourceTU_fn_ssh2_hmac_ctx_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st")))

theorem ssh2_hmac_ctx_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssh2_hmac_ctx_init" Libssh2.Openssl.sourceTU_fn_ssh2_hmac_ctx_init (ssh2_hmac_ctx_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libssh2.Proof.Inferred.Openssl

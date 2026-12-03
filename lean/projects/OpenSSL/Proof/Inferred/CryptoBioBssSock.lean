import OpenSSL.Code.crypto.bio.«bss_sock.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bio/bss_sock.c`: bodies proved under an inferred footprint

`BIO_s_socket`, `BIO_sock_non_fatal_error`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBioBssSock

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_s_socket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_s_socket_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_s_socket.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_s_socket.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_s_socket.retTy rv⌝

theorem BIO_s_socket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BIO_s_socket" ++ prog.globalEnv).lookup "methods_sockp" = some (b0, (.const_ (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "BIO_s_socket" OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_s_socket (BIO_s_socket_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_sock_non_fatal_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_sock_non_fatal_error_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_sock_non_fatal_error.params.map (·.ty)
  retTy := OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_sock_non_fatal_error.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_sock_non_fatal_error.retTy rv⌝

theorem BIO_sock_non_fatal_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BIO_sock_non_fatal_error" OpenSSL.CryptoBio.BssSock.sourceTU_fn_BIO_sock_non_fatal_error (BIO_sock_non_fatal_error_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBioBssSock

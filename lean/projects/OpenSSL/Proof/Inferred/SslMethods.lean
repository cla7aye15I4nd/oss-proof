import OpenSSL.Code.ssl.«methods.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/methods.c`: bodies proved under an inferred footprint

`DTLS_client_method`, `DTLS_method`, `DTLS_server_method`, `TLS_client_method`, `TLS_method`,
`TLS_server_method`, `dtls_bad_ver_client_method`, `dtlsv1_2_client_method`, `dtlsv1_2_method`,
`dtlsv1_2_server_method`, `dtlsv1_3_client_method`, `dtlsv1_3_method`, `dtlsv1_3_server_method`,
`dtlsv1_client_method`, `dtlsv1_method`, `dtlsv1_server_method`, `tlsv1_1_client_method`,
`tlsv1_1_method`, `tlsv1_1_server_method`, `tlsv1_2_client_method`, `tlsv1_2_method`,
`tlsv1_2_server_method`, `tlsv1_3_client_method`, `tlsv1_3_method`, `tlsv1_3_server_method`,
`tlsv1_client_method`, `tlsv1_method`, `tlsv1_server_method`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslMethods

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DTLS_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DTLS_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_client_method.retTy rv⌝

theorem DTLS_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DTLS_client_method" ++ prog.globalEnv).lookup "DTLS_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "DTLS_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_client_method (DTLS_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DTLS_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DTLS_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_method.retTy rv⌝

theorem DTLS_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DTLS_method" ++ prog.globalEnv).lookup "DTLS_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "DTLS_method" OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_method (DTLS_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DTLS_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DTLS_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_server_method.retTy rv⌝

theorem DTLS_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "DTLS_server_method" ++ prog.globalEnv).lookup "DTLS_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "DTLS_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_DTLS_server_method (DTLS_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TLS_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def TLS_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_TLS_client_method.retTy rv⌝

theorem TLS_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "TLS_client_method" ++ prog.globalEnv).lookup "TLS_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "TLS_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_TLS_client_method (TLS_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TLS_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def TLS_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_TLS_method.retTy rv⌝

theorem TLS_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "TLS_method" ++ prog.globalEnv).lookup "TLS_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "TLS_method" OpenSSL.Ssl.Methods.sourceTU_fn_TLS_method (TLS_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TLS_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def TLS_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_TLS_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_TLS_server_method.retTy rv⌝

theorem TLS_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "TLS_server_method" ++ prog.globalEnv).lookup "TLS_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "TLS_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_TLS_server_method (TLS_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtls_bad_ver_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtls_bad_ver_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtls_bad_ver_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtls_bad_ver_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtls_bad_ver_client_method.retTy rv⌝

theorem dtls_bad_ver_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtls_bad_ver_client_method" ++ prog.globalEnv).lookup "dtls_bad_ver_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtls_bad_ver_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtls_bad_ver_client_method (dtls_bad_ver_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_2_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_2_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_client_method.retTy rv⌝

theorem dtlsv1_2_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_2_client_method" ++ prog.globalEnv).lookup "dtlsv1_2_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_2_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_client_method (dtlsv1_2_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_2_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_2_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_method.retTy rv⌝

theorem dtlsv1_2_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_2_method" ++ prog.globalEnv).lookup "dtlsv1_2_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_2_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_method (dtlsv1_2_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_2_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_2_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_server_method.retTy rv⌝

theorem dtlsv1_2_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_2_server_method" ++ prog.globalEnv).lookup "dtlsv1_2_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_2_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_2_server_method (dtlsv1_2_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_3_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_3_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_client_method.retTy rv⌝

theorem dtlsv1_3_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_3_client_method" ++ prog.globalEnv).lookup "dtlsv1_3_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_3_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_client_method (dtlsv1_3_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_3_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_3_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_method.retTy rv⌝

theorem dtlsv1_3_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_3_method" ++ prog.globalEnv).lookup "dtlsv1_3_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_3_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_method (dtlsv1_3_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_3_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_3_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_server_method.retTy rv⌝

theorem dtlsv1_3_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_3_server_method" ++ prog.globalEnv).lookup "dtlsv1_3_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_3_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_3_server_method (dtlsv1_3_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_client_method.retTy rv⌝

theorem dtlsv1_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_client_method" ++ prog.globalEnv).lookup "dtlsv1_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_client_method (dtlsv1_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_method.retTy rv⌝

theorem dtlsv1_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_method" ++ prog.globalEnv).lookup "dtlsv1_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_method (dtlsv1_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `dtlsv1_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def dtlsv1_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_server_method.retTy rv⌝

theorem dtlsv1_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "dtlsv1_server_method" ++ prog.globalEnv).lookup "dtlsv1_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "dtlsv1_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_dtlsv1_server_method (dtlsv1_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_1_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_1_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_client_method.retTy rv⌝

theorem tlsv1_1_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_1_client_method" ++ prog.globalEnv).lookup "tlsv1_1_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_1_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_client_method (tlsv1_1_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_1_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_1_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_method.retTy rv⌝

theorem tlsv1_1_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_1_method" ++ prog.globalEnv).lookup "tlsv1_1_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_1_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_method (tlsv1_1_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_1_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_1_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_server_method.retTy rv⌝

theorem tlsv1_1_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_1_server_method" ++ prog.globalEnv).lookup "tlsv1_1_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_1_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_1_server_method (tlsv1_1_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_2_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_2_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_client_method.retTy rv⌝

theorem tlsv1_2_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_2_client_method" ++ prog.globalEnv).lookup "tlsv1_2_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_2_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_client_method (tlsv1_2_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_2_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_2_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_method.retTy rv⌝

theorem tlsv1_2_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_2_method" ++ prog.globalEnv).lookup "tlsv1_2_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_2_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_method (tlsv1_2_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_2_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_2_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_server_method.retTy rv⌝

theorem tlsv1_2_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_2_server_method" ++ prog.globalEnv).lookup "tlsv1_2_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_2_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_2_server_method (tlsv1_2_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_3_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_3_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_client_method.retTy rv⌝

theorem tlsv1_3_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_3_client_method" ++ prog.globalEnv).lookup "tlsv1_3_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_3_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_client_method (tlsv1_3_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_3_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_3_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_method.retTy rv⌝

theorem tlsv1_3_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_3_method" ++ prog.globalEnv).lookup "tlsv1_3_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_3_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_method (tlsv1_3_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_3_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_3_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_server_method.retTy rv⌝

theorem tlsv1_3_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_3_server_method" ++ prog.globalEnv).lookup "tlsv1_3_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_3_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_3_server_method (tlsv1_3_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_client_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_client_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_client_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_client_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_client_method.retTy rv⌝

theorem tlsv1_client_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_client_method" ++ prog.globalEnv).lookup "tlsv1_client_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_client_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_client_method (tlsv1_client_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_method.retTy rv⌝

theorem tlsv1_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_method" ++ prog.globalEnv).lookup "tlsv1_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_method (tlsv1_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tlsv1_server_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def tlsv1_server_method_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_server_method.params.map (·.ty)
  retTy := OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_server_method.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_server_method.retTy rv⌝

theorem tlsv1_server_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tlsv1_server_method" ++ prog.globalEnv).lookup "tlsv1_server_method_data" = some (b0, (.const_ (.typedef "SSL_METHOD" (.structTy "ssl_method_st"))))) :
    PCMBodyValid prog cfg ext n "tlsv1_server_method" OpenSSL.Ssl.Methods.sourceTU_fn_tlsv1_server_method (tlsv1_server_method_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslMethods

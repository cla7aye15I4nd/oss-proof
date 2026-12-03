import OpenSSL.Code.ssl.«t1_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/t1_lib.c`: bodies proved under an inferred footprint

`SSL_SESSION_get_max_fragment_length`, `inferred_keytype`, `ssl_hmac_get0_EVP_MAC_CTX`,
`tls1_get_formatlist`, `tls_group_ix_cmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslT1Lib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_SESSION_get_max_fragment_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SSL_SESSION_get_max_fragment_length_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.T1Lib.sourceTU_fn_SSL_SESSION_get_max_fragment_length.params.map (·.ty)
  retTy := OpenSSL.Ssl.T1Lib.sourceTU_fn_SSL_SESSION_get_max_fragment_length.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 856 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 856) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.T1Lib.sourceTU_fn_SSL_SESSION_get_max_fragment_length.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 856) g.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2)

theorem SSL_SESSION_get_max_fragment_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_session_st") "ext" = some (800, (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hostname", (.ptr (.int .i8))), ("tick", (.ptr (.int .u8))), ("ticklen", (.typedef "size_t" (.int .u64))), ("tick_lifetime_hint", (.int .u64)), ("tick_age_add", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("max_early_data", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("alpn_selected", (.ptr (.int .u8))), ("alpn_selected_len", (.typedef "size_t" (.int .u64))), ("max_fragment_len_mode", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "max_fragment_len_mode" = some (56, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "SSL_SESSION_get_max_fragment_length" OpenSSL.Ssl.T1Lib.sourceTU_fn_SSL_SESSION_get_max_fragment_length (SSL_SESSION_get_max_fragment_length_inferred_spec prog.tags) := by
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

/-- `inferred_keytype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def inferred_keytype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.T1Lib.sourceTU_fn_inferred_keytype.params.map (·.ty)
  retTy := OpenSSL.Ssl.T1Lib.sourceTU_fn_inferred_keytype.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.T1Lib.sourceTU_fn_inferred_keytype.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2

theorem inferred_keytype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tls_sigalg_info_st") "keytype" = some (64, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "tls_sigalg_info_st") "sig_name" = some (32, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "tls_sigalg_info_st") "sigalg_name" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "inferred_keytype" OpenSSL.Ssl.T1Lib.sourceTU_fn_inferred_keytype (inferred_keytype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_hmac_get0_EVP_MAC_CTX`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ssl_hmac_get0_EVP_MAC_CTX_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.T1Lib.sourceTU_fn_ssl_hmac_get0_EVP_MAC_CTX.params.map (·.ty)
  retTy := OpenSSL.Ssl.T1Lib.sourceTU_fn_ssl_hmac_get0_EVP_MAC_CTX.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.T1Lib.sourceTU_fn_ssl_hmac_get0_EVP_MAC_CTX.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))) g.2.2.2

theorem ssl_hmac_get0_EVP_MAC_CTX_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_hmac_st") "ctx" = some (0, (.ptr (.typedef "EVP_MAC_CTX" (.structTy "evp_mac_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ssl_hmac_get0_EVP_MAC_CTX" OpenSSL.Ssl.T1Lib.sourceTU_fn_ssl_hmac_get0_EVP_MAC_CTX (ssl_hmac_get0_EVP_MAC_CTX_inferred_spec prog.tags) := by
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

/-- `tls1_get_formatlist`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls1_get_formatlist_inferred_spec (tags : TypeEnv) (_b3 : BlockId) (_b5 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.T1Lib.sourceTU_fn_tls1_get_formatlist.params.map (·.ty)
  retTy := OpenSSL.Ssl.T1Lib.sourceTU_fn_tls1_get_formatlist.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 2560 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2256) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2560) g.2.2.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.T1Lib.sourceTU_fn_tls1_get_formatlist.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2256) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "cert_st")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2560) g.2.2.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)

theorem tls1_get_formatlist_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {b5 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "options" = some (2560, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connection_st") "cert" = some (2256, (.ptr (.structTy "cert_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cert_st") "cert_flags" = some (28, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hgv3 : (prog.fnStatics "tls1_get_formatlist" ++ prog.globalEnv).lookup "ecformats_all" = some (b3, (.array (.const_ (.int .u8)) (some 3))))
    (hgv5 : (prog.fnStatics "tls1_get_formatlist" ++ prog.globalEnv).lookup "ecformats_default" = some (b5, (.array (.const_ (.int .u8)) (some 1)))) :
    PCMBodyValid prog cfg ext n "tls1_get_formatlist" OpenSSL.Ssl.T1Lib.sourceTU_fn_tls1_get_formatlist (tls1_get_formatlist_inferred_spec prog.tags b3 b5) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b4, o4, q, v0, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_group_ix_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tls_group_ix_cmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Ssl.T1Lib.sourceTU_fn_tls_group_ix_cmp.params.map (·.ty)
  retTy := OpenSSL.Ssl.T1Lib.sourceTU_fn_tls_group_ix_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 16 × BitVec 64 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 28 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "TLS_GROUP_IX" (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "TLS_GROUP_IX" (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]))))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Ssl.T1Lib.sourceTU_fn_tls_group_ix_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "TLS_GROUP_IX" (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]))))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.const_ (.ptr (.const_ (.typedef "TLS_GROUP_IX" (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]))))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st"))) (.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 28) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem tls_group_ix_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]) "grp" = some (0, (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "tls_group_info_st") "group_id" = some (28, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("grp", (.ptr (.typedef "TLS_GROUP_INFO" (.structTy "tls_group_info_st")))), ("ix", (.typedef "size_t" (.int .u64)))]) "ix" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "tls_group_ix_cmp" OpenSSL.Ssl.T1Lib.sourceTU_fn_tls_group_ix_cmp (tls_group_ix_cmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, q, v6, v2, v7, v5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslT1Lib

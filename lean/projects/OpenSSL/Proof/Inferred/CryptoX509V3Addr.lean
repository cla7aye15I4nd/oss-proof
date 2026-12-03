import OpenSSL.Code.crypto.x509.«v3_addr.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_addr.c`: bodies proved under an inferred footprint

`IPAddrBlocks_it`, `IPAddressChoice_it`, `IPAddressFamily_check_len`, `IPAddressFamily_it`,
`IPAddressOrRange_it`, `IPAddressRange_it`, `X509v3_addr_get_afi`, `X509v3_addr_get_safi`,
`length_from_afi`, `ossl_check_IPAddressFamily_compfunc_type`,
`ossl_check_IPAddressFamily_freefunc_type`, `ossl_check_IPAddressFamily_sk_type`,
`ossl_check_IPAddressFamily_type`, `ossl_check_IPAddressOrRange_compfunc_type`,
`ossl_check_IPAddressOrRange_sk_type`, `ossl_check_IPAddressOrRange_type`,
`ossl_check_const_IPAddressFamily_sk_type`, `ossl_check_const_IPAddressOrRange_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Addr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddrBlocks_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def IPAddrBlocks_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddrBlocks_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddrBlocks_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddrBlocks_it.retTy rv⌝

theorem IPAddrBlocks_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "IPAddrBlocks_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "IPAddrBlocks_it" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddrBlocks_it (IPAddrBlocks_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddressChoice_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def IPAddressChoice_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressChoice_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressChoice_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressChoice_it.retTy rv⌝

theorem IPAddressChoice_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "IPAddressChoice_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "IPAddressChoice_it" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressChoice_it (IPAddressChoice_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddressFamily_check_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def IPAddressFamily_check_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_check_len.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_check_len.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_check_len.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2)

theorem IPAddressFamily_check_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "IPAddressFamily_st") "addressFamily" = some (0, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "IPAddressFamily_check_len" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_check_len (IPAddressFamily_check_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddressFamily_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def IPAddressFamily_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_it.retTy rv⌝

theorem IPAddressFamily_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "IPAddressFamily_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "IPAddressFamily_it" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressFamily_it (IPAddressFamily_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddressOrRange_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def IPAddressOrRange_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressOrRange_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressOrRange_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressOrRange_it.retTy rv⌝

theorem IPAddressOrRange_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "IPAddressOrRange_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "IPAddressOrRange_it" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressOrRange_it (IPAddressOrRange_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IPAddressRange_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def IPAddressRange_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressRange_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressRange_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressRange_it.retTy rv⌝

theorem IPAddressRange_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "IPAddressRange_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "IPAddressRange_it" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_IPAddressRange_it (IPAddressRange_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509v3_addr_get_afi`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509v3_addr_get_afi_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_afi.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_afi.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 1) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_afi.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 1) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2)

theorem X509v3_addr_get_afi_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "IPAddressFamily_st") "addressFamily" = some (0, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509v3_addr_get_afi" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_afi (X509v3_addr_get_afi_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509v3_addr_get_safi`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509v3_addr_get_safi_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_safi.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_safi.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 2) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_safi.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 2) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2)

theorem X509v3_addr_get_safi_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "IPAddressFamily_st") "addressFamily" = some (0, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "X509v3_addr_get_safi" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_X509v3_addr_get_safi (X509v3_addr_get_safi_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `length_from_afi`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def length_from_afi_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_length_from_afi.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_length_from_afi.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_length_from_afi.retTy rv⌝

theorem length_from_afi_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "length_from_afi" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_length_from_afi (length_from_afi_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_IPAddressFamily_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressFamily_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_compfunc_type.retTy rv⌝

theorem ossl_check_IPAddressFamily_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressFamily_compfunc_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_compfunc_type (ossl_check_IPAddressFamily_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_IPAddressFamily_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressFamily_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_freefunc_type.retTy rv⌝

theorem ossl_check_IPAddressFamily_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressFamily_freefunc_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_freefunc_type (ossl_check_IPAddressFamily_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_IPAddressFamily_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressFamily_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_sk_type.retTy rv⌝

theorem ossl_check_IPAddressFamily_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressFamily_sk_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_sk_type (ossl_check_IPAddressFamily_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_IPAddressFamily_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressFamily_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_type.retTy rv⌝

theorem ossl_check_IPAddressFamily_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressFamily_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressFamily_type (ossl_check_IPAddressFamily_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_IPAddressOrRange_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressOrRange_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_compfunc_type.retTy rv⌝

theorem ossl_check_IPAddressOrRange_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressOrRange_compfunc_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_compfunc_type (ossl_check_IPAddressOrRange_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_IPAddressOrRange_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressOrRange_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_sk_type.retTy rv⌝

theorem ossl_check_IPAddressOrRange_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressOrRange_sk_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_sk_type (ossl_check_IPAddressOrRange_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_IPAddressOrRange_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_IPAddressOrRange_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_type.retTy rv⌝

theorem ossl_check_IPAddressOrRange_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_IPAddressOrRange_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_IPAddressOrRange_type (ossl_check_IPAddressOrRange_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_IPAddressFamily_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_IPAddressFamily_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressFamily_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressFamily_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressFamily_sk_type.retTy rv⌝

theorem ossl_check_const_IPAddressFamily_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_IPAddressFamily_sk_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressFamily_sk_type (ossl_check_const_IPAddressFamily_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_IPAddressOrRange_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_IPAddressOrRange_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressOrRange_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressOrRange_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressOrRange_sk_type.retTy rv⌝

theorem ossl_check_const_IPAddressOrRange_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_IPAddressOrRange_sk_type" OpenSSL.CryptoX509.V3Addr.sourceTU_fn_ossl_check_const_IPAddressOrRange_sk_type (ossl_check_const_IPAddressOrRange_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Addr

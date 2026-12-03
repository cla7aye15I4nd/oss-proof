import OpenSSL.Code.crypto.«asn1_dsa.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1_dsa.c`: bodies proved under an inferred footprint

`PACKET_data`, `PACKET_remaining`, `WPACKET_is_null_buf_int`, `maxmaxsize`,
`ossl_quic_vlint_encode_len`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1Dsa

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PACKET_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PACKET_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_data.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.int .u8))) g.2.2.2

theorem PACKET_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("curr", (.ptr (.const_ (.int .u8)))), ("msgstart", (.ptr (.const_ (.int .u8)))), ("remaining", (.typedef "size_t" (.int .u64)))]) "curr" = some (0, (.ptr (.const_ (.int .u8))))) :
    PCMBodyValid prog cfg ext n "PACKET_data" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_data (PACKET_data_inferred_spec prog.tags) := by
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

/-- `PACKET_remaining`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PACKET_remaining_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_remaining.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_remaining.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_remaining.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem PACKET_remaining_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("curr", (.ptr (.const_ (.int .u8)))), ("msgstart", (.ptr (.const_ (.int .u8)))), ("remaining", (.typedef "size_t" (.int .u64)))]) "remaining" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "PACKET_remaining" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_PACKET_remaining (PACKET_remaining_inferred_spec prog.tags) := by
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

/-- `WPACKET_is_null_buf_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def WPACKET_is_null_buf_int_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf_int.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf_int.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "BUF_MEM" (.structTy "buf_mem_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf_int.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "BUF_MEM" (.structTy "buf_mem_st"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.2

theorem WPACKET_is_null_buf_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "wpacket_st") "buf" = some (0, (.ptr (.typedef "BUF_MEM" (.structTy "buf_mem_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "wpacket_st") "staticbuf" = some (8, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "WPACKET_is_null_buf_int" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_WPACKET_is_null_buf_int (WPACKET_is_null_buf_int_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `maxmaxsize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def maxmaxsize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_maxmaxsize.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_maxmaxsize.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_maxmaxsize.retTy rv⌝

theorem maxmaxsize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "maxmaxsize" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_maxmaxsize (maxmaxsize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_vlint_encode_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_vlint_encode_len_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_ossl_quic_vlint_encode_len.params.map (·.ty)
  retTy := OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_ossl_quic_vlint_encode_len.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_ossl_quic_vlint_encode_len.retTy rv⌝

theorem ossl_quic_vlint_encode_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_vlint_encode_len" OpenSSL.Crypto.Asn1Dsa.sourceTU_fn_ossl_quic_vlint_encode_len (ossl_quic_vlint_encode_len_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1Dsa

import OpenSSL.Code.crypto.evp.«encode.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/encode.c`: bodies proved under an inferred footprint

`EVP_DecodeInit`, `EVP_ENCODE_CTX_num`, `EVP_EncodeInit`, `conv_ascii2bin`,
`evp_encode_ctx_set_flags`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpEncode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_DecodeInit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_DecodeInit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_DecodeInit.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_DecodeInit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 84) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 88) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_DecodeInit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 84) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 88) (.int .u32)

theorem EVP_DecodeInit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "num" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "line_num" = some (84, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "flags" = some (88, (.int .u32))) :
    PCMBodyValid prog cfg ext n "EVP_DecodeInit" OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_DecodeInit (EVP_DecodeInit_inferred_spec prog.tags) := by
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

/-- `EVP_ENCODE_CTX_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_ENCODE_CTX_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_ENCODE_CTX_num.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_ENCODE_CTX_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_ENCODE_CTX_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem EVP_ENCODE_CTX_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "num" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "EVP_ENCODE_CTX_num" OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_ENCODE_CTX_num (EVP_ENCODE_CTX_num_inferred_spec prog.tags) := by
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

/-- `EVP_EncodeInit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_EncodeInit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_EncodeInit.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_EncodeInit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 84) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 88) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_EncodeInit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 84) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 88) (.int .u32)

theorem EVP_EncodeInit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "num" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "line_num" = some (84, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "flags" = some (88, (.int .u32))) :
    PCMBodyValid prog cfg ext n "EVP_EncodeInit" OpenSSL.CryptoEvp.Encode.sourceTU_fn_EVP_EncodeInit (EVP_EncodeInit_inferred_spec prog.tags) := by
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

/-- `conv_ascii2bin`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def conv_ascii2bin_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Encode.sourceTU_fn_conv_ascii2bin.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Encode.sourceTU_fn_conv_ascii2bin.retTy
  ghost := BitVec 8 × BlockId × Nat × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ (g.1.toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.1 g.2.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Encode.sourceTU_fn_conv_ascii2bin.retTy rv⌝ ∗
    BlockInfo g.2.1 g.2.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem conv_ascii2bin_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "conv_ascii2bin" OpenSSL.CryptoEvp.Encode.sourceTU_fn_conv_ascii2bin (conv_ascii2bin_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `evp_encode_ctx_set_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def evp_encode_ctx_set_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.Encode.sourceTU_fn_evp_encode_ctx_set_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.Encode.sourceTU_fn_evp_encode_ctx_set_flags.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.Encode.sourceTU_fn_evp_encode_ctx_set_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u32)

theorem evp_encode_ctx_set_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_Encode_Ctx_st") "flags" = some (88, (.int .u32))) :
    PCMBodyValid prog cfg ext n "evp_encode_ctx_set_flags" OpenSSL.CryptoEvp.Encode.sourceTU_fn_evp_encode_ctx_set_flags (evp_encode_ctx_set_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpEncode

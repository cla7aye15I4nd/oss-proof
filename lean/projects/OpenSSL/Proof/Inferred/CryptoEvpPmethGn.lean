import OpenSSL.Code.crypto.evp.«pmeth_gn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/evp/pmeth_gn.c`: bodies proved under an inferred footprint

`EVP_PKEY_CTX_get_cb`, `EVP_PKEY_CTX_get_keygen_info`, `EVP_PKEY_CTX_set_cb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEvpPmethGn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_CTX_get_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_get_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_cb.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_cb.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false)) g.2.2.2

theorem EVP_PKEY_CTX_get_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "pkey_gencb" = some (96, (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false)))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get_cb" OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_cb (EVP_PKEY_CTX_get_cb_inferred_spec prog.tags) := by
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

/-- `EVP_PKEY_CTX_get_keygen_info`: footprint inferred by `pcm_infer_fn`.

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
def EVP_PKEY_CTX_get_keygen_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_keygen_info.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_keygen_info.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ (¬g.2.2.1.toInt = -1 → ¬g.2.2.1.toInt < 0 → ¬g.2.2.1.toInt ≥ g.2.2.2.2.2.2.1.toInt → g.2.2.1.toInt.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.2.2.1 (.ptr (.int .i32)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.int .i32) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_keygen_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.2.2.2.1 (.ptr (.int .i32)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.int .i32) g.2.2.2.2.2.2.2

theorem EVP_PKEY_CTX_get_keygen_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "keygen_info_count" = some (112, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "keygen_info" = some (104, (.ptr (.int .i32)))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_get_keygen_info" OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_get_keygen_info (EVP_PKEY_CTX_get_keygen_info_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EVP_PKEY_CTX_set_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def EVP_PKEY_CTX_set_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_set_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_set_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_set_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false))

theorem EVP_PKEY_CTX_set_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "evp_pkey_ctx_st") "pkey_gencb" = some (96, (.typedef "EVP_PKEY_gen_cb *" (.fnPtr (.int .i32) [(.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st")))] false)))) :
    PCMBodyValid prog cfg ext n "EVP_PKEY_CTX_set_cb" OpenSSL.CryptoEvp.PmethGn.sourceTU_fn_EVP_PKEY_CTX_set_cb (EVP_PKEY_CTX_set_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEvpPmethGn

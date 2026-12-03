import OpenSSL.Code.crypto.siphash.«siphash.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/siphash/siphash.c`: bodies proved under an inferred footprint

`SipHash_ctx_size`, `SipHash_hash_size`, `siphash_adjust_hash_size`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoSiphashSiphash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SipHash_ctx_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SipHash_ctx_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_ctx_size.params.map (·.ty)
  retTy := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_ctx_size.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_ctx_size.retTy rv⌝

theorem SipHash_ctx_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SipHash_ctx_size" OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_ctx_size (SipHash_ctx_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SipHash_hash_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SipHash_hash_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_hash_size.params.map (·.ty)
  retTy := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_hash_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_hash_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 44) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem SipHash_hash_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "siphash_st") "hash_size" = some (44, (.int .u32))) :
    PCMBodyValid prog cfg ext n "SipHash_hash_size" OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_hash_size (SipHash_hash_size_inferred_spec prog.tags) := by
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

/-- `siphash_adjust_hash_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def siphash_adjust_hash_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_siphash_adjust_hash_size.params.map (·.ty)
  retTy := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_siphash_adjust_hash_size.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_siphash_adjust_hash_size.retTy rv⌝

theorem siphash_adjust_hash_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "siphash_adjust_hash_size" OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_siphash_adjust_hash_size (siphash_adjust_hash_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoSiphashSiphash

import OpenSSL.Code.crypto.siphash.«siphash.c»
import OpenSSL.Proof.Inferred.CryptoSiphashSiphash
import SepLogic.PCM.AutoSegment

/-!
# `crypto/siphash/siphash.c`: bodies that call functions

`SipHash_set_hash_size`.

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

namespace OpenSSL.Proof.Inferred2.CryptoSiphashSiphash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SipHash_set_hash_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `siphash_adjust_hash_size`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SipHash_set_hash_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_set_hash_size.params.map (·.ty)
  retTy := OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_set_hash_size.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 44 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 44) (.int .u32) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_set_hash_size.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 44) (.int .u32)

theorem SipHash_set_hash_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "SipHash_set_hash_size" ++ prog.globalEnv).lookup "siphash_adjust_hash_size" = none)
    (hce0 : enumConst? prog.tags "siphash_adjust_hash_size" = none)
    (hcp0 : prog.fnProtos "siphash_adjust_hash_size" = some ((OpenSSL.Proof.Inferred.CryptoSiphashSiphash.siphash_adjust_hash_size_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoSiphashSiphash.siphash_adjust_hash_size_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoSiphashSiphash.siphash_adjust_hash_size_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "siphash_adjust_hash_size" (OpenSSL.Proof.Inferred.CryptoSiphashSiphash.siphash_adjust_hash_size_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "siphash_st") "hash_size" = some (44, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "siphash_st") "v1" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "SipHash_set_hash_size" OpenSSL.CryptoSiphash.Siphash.sourceTU_fn_SipHash_set_hash_size (SipHash_set_hash_size_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoSiphashSiphash

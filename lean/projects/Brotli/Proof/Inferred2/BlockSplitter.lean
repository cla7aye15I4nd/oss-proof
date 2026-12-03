import Brotli.Code.c.enc.«block_splitter.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/block_splitter.c`: bodies that call functions

`BrotliDestroyBlockSplit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Brotli/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred2.BlockSplitter

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDestroyBlockSplit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDestroyBlockSplit_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BlockSplitter.sourceTU_fn_BrotliDestroyBlockSplit.params.map (·.ty)
  retTy := Brotli.BlockSplitter.sourceTU_fn_BrotliDestroyBlockSplit.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BlockSplitter.sourceTU_fn_BrotliDestroyBlockSplit.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))

theorem BrotliDestroyBlockSplit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliDestroyBlockSplit" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockSplit") "types" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockSplit") "lengths" = some (24, (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "BrotliDestroyBlockSplit" Brotli.BlockSplitter.sourceTU_fn_BrotliDestroyBlockSplit (BrotliDestroyBlockSplit_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred2.BlockSplitter

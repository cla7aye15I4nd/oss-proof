import Brotli.Code.c.dec.«bit_reader.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/dec/bit_reader.c`: bodies that call functions

`BrotliBitReaderRestoreState`, `BrotliFillBitWindow16`.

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

namespace Brotli.Proof.Inferred2.BitReader

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliBitReaderRestoreState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliBitReaderSetInput`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliBitReaderRestoreState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BitReader.sourceTU_fn_BrotliBitReaderRestoreState.params.map (·.ty)
  retTy := Brotli.BitReader.sourceTU_fn_BrotliBitReaderRestoreState.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BitReader.sourceTU_fn_BrotliBitReaderRestoreState.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1)

theorem BrotliBitReaderRestoreState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliBitReaderRestoreState" ++ prog.globalEnv).lookup "BrotliBitReaderSetInput" = none)
    (hce0 : enumConst? prog.tags "BrotliBitReaderSetInput" = none)
    (hcp0 : prog.fnProtos "BrotliBitReaderSetInput" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliBitReaderSetInput" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("avail_in", (.typedef "size_t" (.int .u64)))]) "val_" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("avail_in", (.typedef "size_t" (.int .u64)))]) "bit_pos_" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("avail_in", (.typedef "size_t" (.int .u64)))]) "next_in" = some (16, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("avail_in", (.typedef "size_t" (.int .u64)))]) "avail_in" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "BrotliBitReaderRestoreState" Brotli.BitReader.sourceTU_fn_BrotliBitReaderRestoreState (BrotliBitReaderRestoreState_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v4, v6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliFillBitWindow16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFillBitWindow`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliFillBitWindow16_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BitReader.sourceTU_fn_BrotliFillBitWindow16.params.map (·.ty)
  retTy := Brotli.BitReader.sourceTU_fn_BrotliFillBitWindow16.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BitReader.sourceTU_fn_BrotliFillBitWindow16.retTy rv⌝

theorem BrotliFillBitWindow16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliFillBitWindow16" ++ prog.globalEnv).lookup "BrotliFillBitWindow" = none)
    (hce0 : enumConst? prog.tags "BrotliFillBitWindow" = none)
    (hcp0 : prog.fnProtos "BrotliFillBitWindow" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFillBitWindow" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliFillBitWindow16" Brotli.BitReader.sourceTU_fn_BrotliFillBitWindow16 (BrotliFillBitWindow16_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred2.BitReader

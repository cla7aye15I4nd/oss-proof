import Brotli.Code.c.dec.«bit_reader.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/dec/bit_reader.c`: bodies proved under an inferred footprint

`BrotliGetAvailableBits`, `BrotliGetBitsUnmasked`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.BitReader

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliGetAvailableBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliGetAvailableBits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BitReader.sourceTU_fn_BrotliGetAvailableBits.params.map (·.ty)
  retTy := Brotli.BitReader.sourceTU_fn_BrotliGetAvailableBits.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BitReader.sourceTU_fn_BrotliGetAvailableBits.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem BrotliGetAvailableBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]) "bit_pos_" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BrotliGetAvailableBits" Brotli.BitReader.sourceTU_fn_BrotliGetAvailableBits (BrotliGetAvailableBits_inferred_spec prog.tags) := by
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

/-- `BrotliGetBitsUnmasked`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliGetBitsUnmasked_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BitReader.sourceTU_fn_BrotliGetBitsUnmasked.params.map (·.ty)
  retTy := Brotli.BitReader.sourceTU_fn_BrotliGetBitsUnmasked.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BitReader.sourceTU_fn_BrotliGetBitsUnmasked.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem BrotliGetBitsUnmasked_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]) "val_" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "BrotliGetBitsUnmasked" Brotli.BitReader.sourceTU_fn_BrotliGetBitsUnmasked (BrotliGetBitsUnmasked_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred.BitReader

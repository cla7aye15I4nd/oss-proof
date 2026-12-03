import Brotli.Code.c.enc.«backward_references.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/backward_references.c`: bodies proved under an inferred footprint

`AddrH40`, `AddrH41`, `AddrH42`, `BackwardMatchLength`,
`BackwardReferencePenaltyUsingLastDistance`, `BackwardReferenceScoreUsingLastDistance`,
`BanksH40`, `BanksH41`, `BanksH42`, `CommandCopyLen`, `CommandCopyLenCode`,
`CommandDistanceContext`, `ComputeDistanceCode`, `GetCopyBase`, `GetCopyExtra`, `GetInsertBase`,
`GetInsertExtra`, `HashByteHROLLING`, `HashByteHROLLING_FAST`, `HashMemAllocInBytesH2`,
`HashMemAllocInBytesH3`, `HashMemAllocInBytesH4`, `HashMemAllocInBytesH40`,
`HashMemAllocInBytesH41`, `HashMemAllocInBytesH42`, `HashMemAllocInBytesH54`,
`HashMemAllocInBytesHROLLING`, `HashMemAllocInBytesHROLLING_FAST`, `HashTypeLengthH10`,
`HashTypeLengthH2`, `HashTypeLengthH3`, `HashTypeLengthH4`, `HashTypeLengthH40`,
`HashTypeLengthH41`, `HashTypeLengthH42`, `HashTypeLengthH5`, `HashTypeLengthH54`,
`HashTypeLengthH58`, `HashTypeLengthH59`, `HashTypeLengthH6`, `HashTypeLengthH68`,
`HashTypeLengthHROLLING`, `HashTypeLengthHROLLING_FAST`, `InitBackwardMatch`,
`InitDictionaryBackwardMatch`, `IsBase64Char`, `LeftChildIndexH10`,
`LiteralSpreeLengthForSparseSearch`, `MaxHashTableSize`, `MaxZopfliCandidates`, `MaxZopfliLen`,
`MinimumBetterLength`, `PrepareDistanceCacheH2`, `PrepareDistanceCacheH3`,
`PrepareDistanceCacheH4`, `PrepareDistanceCacheH54`, `PrepareDistanceCacheHROLLING`,
`PrepareDistanceCacheHROLLING_FAST`, `RightChildIndexH10`, `ShouldUseSimdHasher`,
`StoreHROLLING`, `StoreHROLLING_FAST`, `StoreLookaheadH10`, `StoreLookaheadH2`,
`StoreLookaheadH3`, `StoreLookaheadH4`, `StoreLookaheadH40`, `StoreLookaheadH41`,
`StoreLookaheadH42`, `StoreLookaheadH5`, `StoreLookaheadH54`, `StoreLookaheadH58`,
`StoreLookaheadH59`, `StoreLookaheadH6`, `StoreLookaheadH68`, `StoreLookaheadHROLLING`,
`StoreLookaheadHROLLING_FAST`, `StoreRangeHROLLING`, `StoreRangeHROLLING_FAST`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.BackwardReferences

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `AddrH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AddrH40_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_AddrH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_AddrH40.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_AddrH40.retTy rv⌝

theorem AddrH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AddrH40" Brotli.BackwardReferences.sourceTU_fn_AddrH40 (AddrH40_inferred_spec prog.tags) := by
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

/-- `AddrH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AddrH41_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_AddrH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_AddrH41.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_AddrH41.retTy rv⌝

theorem AddrH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AddrH41" Brotli.BackwardReferences.sourceTU_fn_AddrH41 (AddrH41_inferred_spec prog.tags) := by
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

/-- `AddrH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AddrH42_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_AddrH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_AddrH42.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_AddrH42.retTy rv⌝

theorem AddrH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "AddrH42" Brotli.BackwardReferences.sourceTU_fn_AddrH42 (AddrH42_inferred_spec prog.tags) := by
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

/-- `BackwardMatchLength`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BackwardMatchLength_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLength.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLength.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLength.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem BackwardMatchLength_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BackwardMatch") "length_and_code" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "BackwardMatchLength" Brotli.BackwardReferences.sourceTU_fn_BackwardMatchLength (BackwardMatchLength_inferred_spec prog.tags) := by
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

/-- `BackwardReferencePenaltyUsingLastDistance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BackwardReferencePenaltyUsingLastDistance_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BackwardReferencePenaltyUsingLastDistance.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BackwardReferencePenaltyUsingLastDistance.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BackwardReferencePenaltyUsingLastDistance.retTy rv⌝

theorem BackwardReferencePenaltyUsingLastDistance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BackwardReferencePenaltyUsingLastDistance" Brotli.BackwardReferences.sourceTU_fn_BackwardReferencePenaltyUsingLastDistance (BackwardReferencePenaltyUsingLastDistance_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BackwardReferenceScoreUsingLastDistance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BackwardReferenceScoreUsingLastDistance_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScoreUsingLastDistance.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScoreUsingLastDistance.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScoreUsingLastDistance.retTy rv⌝

theorem BackwardReferenceScoreUsingLastDistance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BackwardReferenceScoreUsingLastDistance" Brotli.BackwardReferences.sourceTU_fn_BackwardReferenceScoreUsingLastDistance (BackwardReferenceScoreUsingLastDistance_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BanksH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BanksH40_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BanksH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BanksH40.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BanksH40.retTy rv⌝

theorem BanksH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BanksH40" Brotli.BackwardReferences.sourceTU_fn_BanksH40 (BanksH40_inferred_spec prog.tags) := by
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

/-- `BanksH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BanksH41_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BanksH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BanksH41.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BanksH41.retTy rv⌝

theorem BanksH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BanksH41" Brotli.BackwardReferences.sourceTU_fn_BanksH41 (BanksH41_inferred_spec prog.tags) := by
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

/-- `BanksH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BanksH42_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_BanksH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_BanksH42.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_BanksH42.retTy rv⌝

theorem BanksH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BanksH42" Brotli.BackwardReferences.sourceTU_fn_BanksH42 (BanksH42_inferred_spec prog.tags) := by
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

/-- `CommandCopyLen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CommandCopyLen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_CommandCopyLen.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_CommandCopyLen.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_CommandCopyLen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem CommandCopyLen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Command") "copy_len_" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "CommandCopyLen" Brotli.BackwardReferences.sourceTU_fn_CommandCopyLen (CommandCopyLen_inferred_spec prog.tags) := by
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

/-- `CommandCopyLenCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CommandCopyLenCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_CommandCopyLenCode.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_CommandCopyLenCode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit ∧ (-2147483648 ≤   (↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat &&& 33554431) : Int).bmod 4294967296 +    ((↑((↑(BitVec.ofInt 32 (↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat / 33554432) : Int) |||                BitVec.ofInt 32                 (↑(((↑(((↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat / 33554432) : Int) %                            (↑4294967296 : Int)).toNat &&&                          64) :                        Int) %                       (↑4294967296 : Int)).toNat *                     2 %                    4294967296) :                  Int)).toNat :             Int) %            (↑256 : Int)).toNat :         Int).bmod       256).bmod     4294967296 ∧  (↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat &&& 33554431) : Int).bmod 4294967296 +    ((↑((↑(BitVec.ofInt 32 (↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat / 33554432) : Int) |||                BitVec.ofInt 32                 (↑(((↑(((↑(((↑g.2.2.2.toNat : Int) % (↑4294967296 : Int)).toNat / 33554432) : Int) %                            (↑4294967296 : Int)).toNat &&&                          64) :                        Int) %                       (↑4294967296 : Int)).toNat *                     2 %                    4294967296) :                  Int)).toNat :             Int) %            (↑256 : Int)).toNat :         Int).bmod       256).bmod     4294967296 ≤   2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_CommandCopyLenCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem CommandCopyLenCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Command") "copy_len_" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "CommandCopyLenCode" Brotli.BackwardReferences.sourceTU_fn_CommandCopyLenCode (CommandCopyLenCode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CommandDistanceContext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CommandDistanceContext_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_CommandDistanceContext.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_CommandDistanceContext.retTy
  ghost := BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_CommandDistanceContext.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)

theorem CommandDistanceContext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Command") "cmd_prefix_" = some (12, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "CommandDistanceContext" Brotli.BackwardReferences.sourceTU_fn_CommandDistanceContext (CommandDistanceContext_inferred_spec prog.tags) := by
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

/-- `ComputeDistanceCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ComputeDistanceCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_ComputeDistanceCode.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_ComputeDistanceCode.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_ComputeDistanceCode.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)

theorem ComputeDistanceCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ComputeDistanceCode" Brotli.BackwardReferences.sourceTU_fn_ComputeDistanceCode (ComputeDistanceCode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, q, v0, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GetCopyBase`: footprint inferred by `pcm_infer_fn`.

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
def GetCopyBase_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_GetCopyBase.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_GetCopyBase.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_GetCopyBase.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem GetCopyBase_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "GetCopyBase" ++ prog.globalEnv).lookup "kBrotliCopyBase" = some (b1, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 24)))) :
    PCMBodyValid prog cfg ext n "GetCopyBase" Brotli.BackwardReferences.sourceTU_fn_GetCopyBase (GetCopyBase_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GetCopyExtra`: footprint inferred by `pcm_infer_fn`.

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
def GetCopyExtra_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_GetCopyExtra.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_GetCopyExtra.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_GetCopyExtra.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem GetCopyExtra_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "GetCopyExtra" ++ prog.globalEnv).lookup "kBrotliCopyExtra" = some (b1, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 24)))) :
    PCMBodyValid prog cfg ext n "GetCopyExtra" Brotli.BackwardReferences.sourceTU_fn_GetCopyExtra (GetCopyExtra_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GetInsertBase`: footprint inferred by `pcm_infer_fn`.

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
def GetInsertBase_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_GetInsertBase.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_GetInsertBase.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_GetInsertBase.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem GetInsertBase_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "GetInsertBase" ++ prog.globalEnv).lookup "kBrotliInsBase" = some (b1, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 24)))) :
    PCMBodyValid prog cfg ext n "GetInsertBase" Brotli.BackwardReferences.sourceTU_fn_GetInsertBase (GetInsertBase_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GetInsertExtra`: footprint inferred by `pcm_infer_fn`.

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
def GetInsertExtra_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_GetInsertExtra.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_GetInsertExtra.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_GetInsertExtra.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem GetInsertExtra_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "GetInsertExtra" ++ prog.globalEnv).lookup "kBrotliInsExtra" = some (b1, (.array (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 24)))) :
    PCMBodyValid prog cfg ext n "GetInsertExtra" Brotli.BackwardReferences.sourceTU_fn_GetInsertExtra (GetInsertExtra_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashByteHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashByteHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING.retTy rv⌝

theorem HashByteHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashByteHROLLING" Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING (HashByteHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashByteHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashByteHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING_FAST.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING_FAST.retTy rv⌝

theorem HashByteHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashByteHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_HashByteHROLLING_FAST (HashByteHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH2`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH2_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH2.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH2.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH2.retTy rv⌝

theorem HashMemAllocInBytesH2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH2" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH2 (HashMemAllocInBytesH2_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH3`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH3_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH3.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH3.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH3.retTy rv⌝

theorem HashMemAllocInBytesH3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH3" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH3 (HashMemAllocInBytesH3_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH4`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH4_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH4.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH4.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH4.retTy rv⌝

theorem HashMemAllocInBytesH4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH4" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH4 (HashMemAllocInBytesH4_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH40_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH40.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑((↑((↑4 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int) +                (↑((↑((↑((↑2 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) +       (↑((↑((↑((↑1 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑65536 : Int) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int))))).length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH40.retTy rv⌝

theorem HashMemAllocInBytesH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH40" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH40 (HashMemAllocInBytesH40_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH41_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH41.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑((↑((↑4 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int) +                (↑((↑((↑((↑2 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) +       (↑((↑((↑((↑1 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑65536 : Int) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int))))).length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH41.retTy rv⌝

theorem HashMemAllocInBytesH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH41" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH41 (HashMemAllocInBytesH41_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH42_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH42.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length) ∧ (1 <  (g.2.2.2.2.2.2.2.set 0    (Val.int IntKind.u64     (BitVec.ofInt 64      ((↑((↑(((↑((↑((↑((↑4 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int) +                (↑((↑((↑((↑2 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑32768 : Int) %                        (↑18446744073709551616 : Int)).toNat :                     Int) %                    (↑18446744073709551616 : Int)).toNat :                 Int)) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int) +       (↑((↑((↑((↑1 : Int) % (↑18446744073709551616 : Int)).toNat : Int) * (↑65536 : Int) %               (↑18446744073709551616 : Int)).toNat :            Int) %           (↑18446744073709551616 : Int)).toNat :        Int))))).length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH42.retTy rv⌝

theorem HashMemAllocInBytesH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH42" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH42 (HashMemAllocInBytesH42_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesH54`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesH54_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH54.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH54.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH54.retTy rv⌝

theorem HashMemAllocInBytesH54_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesH54" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesH54 (HashMemAllocInBytesH54_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesHROLLING`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesHROLLING_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING.retTy rv⌝

theorem HashMemAllocInBytesHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesHROLLING" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING (HashMemAllocInBytesHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashMemAllocInBytesHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashMemAllocInBytesHROLLING_FAST_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING_FAST.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.1 g.2.2.2.2.2.1 Frac.full (.int .u64) g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING_FAST.retTy rv⌝

theorem HashMemAllocInBytesHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashMemAllocInBytesHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_HashMemAllocInBytesHROLLING_FAST (HashMemAllocInBytesHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH10_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH10.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH10.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH10.retTy rv⌝

theorem HashTypeLengthH10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH10" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH10 (HashTypeLengthH10_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH2_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH2.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH2.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH2.retTy rv⌝

theorem HashTypeLengthH2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH2" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH2 (HashTypeLengthH2_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH3_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH3.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH3.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH3.retTy rv⌝

theorem HashTypeLengthH3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH3" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH3 (HashTypeLengthH3_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH4_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH4.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH4.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH4.retTy rv⌝

theorem HashTypeLengthH4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH4" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH4 (HashTypeLengthH4_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH40_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH40.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH40.retTy rv⌝

theorem HashTypeLengthH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH40" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH40 (HashTypeLengthH40_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH41_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH41.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH41.retTy rv⌝

theorem HashTypeLengthH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH41" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH41 (HashTypeLengthH41_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH42_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH42.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH42.retTy rv⌝

theorem HashTypeLengthH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH42" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH42 (HashTypeLengthH42_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH5_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH5.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH5.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH5.retTy rv⌝

theorem HashTypeLengthH5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH5" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH5 (HashTypeLengthH5_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH54`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH54_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH54.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH54.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH54.retTy rv⌝

theorem HashTypeLengthH54_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH54" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH54 (HashTypeLengthH54_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH58`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH58_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH58.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH58.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH58.retTy rv⌝

theorem HashTypeLengthH58_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH58" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH58 (HashTypeLengthH58_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH59`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH59_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH59.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH59.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH59.retTy rv⌝

theorem HashTypeLengthH59_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH59" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH59 (HashTypeLengthH59_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH6_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH6.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH6.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH6.retTy rv⌝

theorem HashTypeLengthH6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH6" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH6 (HashTypeLengthH6_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthH68`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthH68_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH68.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH68.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH68.retTy rv⌝

theorem HashTypeLengthH68_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthH68" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthH68 (HashTypeLengthH68_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING.retTy rv⌝

theorem HashTypeLengthHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthHROLLING" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING (HashTypeLengthHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HashTypeLengthHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HashTypeLengthHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING_FAST.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING_FAST.retTy rv⌝

theorem HashTypeLengthHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HashTypeLengthHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_HashTypeLengthHROLLING_FAST (HashTypeLengthHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitBackwardMatch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitBackwardMatch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_InitBackwardMatch.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_InitBackwardMatch.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_InitBackwardMatch.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem InitBackwardMatch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BackwardMatch") "distance" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BackwardMatch") "length_and_code" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "InitBackwardMatch" Brotli.BackwardReferences.sourceTU_fn_InitBackwardMatch (InitBackwardMatch_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitDictionaryBackwardMatch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitDictionaryBackwardMatch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_InitDictionaryBackwardMatch.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_InitDictionaryBackwardMatch.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_InitDictionaryBackwardMatch.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem InitDictionaryBackwardMatch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BackwardMatch") "distance" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BackwardMatch") "length_and_code" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "InitDictionaryBackwardMatch" Brotli.BackwardReferences.sourceTU_fn_InitDictionaryBackwardMatch (InitDictionaryBackwardMatch_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `IsBase64Char`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def IsBase64Char_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_IsBase64Char.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_IsBase64Char.retTy
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_IsBase64Char.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem IsBase64Char_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "IsBase64Char" ++ prog.globalEnv).lookup "kIsBase64" = some (b1, (.array (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 256)))) :
    PCMBodyValid prog cfg ext n "IsBase64Char" Brotli.BackwardReferences.sourceTU_fn_IsBase64Char (IsBase64Char_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `LeftChildIndexH10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def LeftChildIndexH10_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_LeftChildIndexH10.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_LeftChildIndexH10.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_LeftChildIndexH10.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem LeftChildIndexH10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "H10") "window_mask_" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "LeftChildIndexH10" Brotli.BackwardReferences.sourceTU_fn_LeftChildIndexH10 (LeftChildIndexH10_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `LiteralSpreeLengthForSparseSearch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def LiteralSpreeLengthForSparseSearch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_LiteralSpreeLengthForSparseSearch.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_LiteralSpreeLengthForSparseSearch.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_LiteralSpreeLengthForSparseSearch.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem LiteralSpreeLengthForSparseSearch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "LiteralSpreeLengthForSparseSearch" Brotli.BackwardReferences.sourceTU_fn_LiteralSpreeLengthForSparseSearch (LiteralSpreeLengthForSparseSearch_inferred_spec prog.tags) := by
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

/-- `MaxHashTableSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MaxHashTableSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_MaxHashTableSize.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_MaxHashTableSize.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_MaxHashTableSize.retTy rv⌝

theorem MaxHashTableSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MaxHashTableSize" Brotli.BackwardReferences.sourceTU_fn_MaxHashTableSize (MaxHashTableSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MaxZopfliCandidates`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def MaxZopfliCandidates_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_MaxZopfliCandidates.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_MaxZopfliCandidates.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_MaxZopfliCandidates.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem MaxZopfliCandidates_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "MaxZopfliCandidates" Brotli.BackwardReferences.sourceTU_fn_MaxZopfliCandidates (MaxZopfliCandidates_inferred_spec prog.tags) := by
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

/-- `MaxZopfliLen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def MaxZopfliLen_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_MaxZopfliLen.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_MaxZopfliLen.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_MaxZopfliLen.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem MaxZopfliLen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "MaxZopfliLen" Brotli.BackwardReferences.sourceTU_fn_MaxZopfliLen (MaxZopfliLen_inferred_spec prog.tags) := by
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

/-- `MinimumBetterLength`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MinimumBetterLength_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_MinimumBetterLength.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_MinimumBetterLength.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_MinimumBetterLength.retTy rv⌝

theorem MinimumBetterLength_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MinimumBetterLength" Brotli.BackwardReferences.sourceTU_fn_MinimumBetterLength (MinimumBetterLength_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PrepareDistanceCacheH2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH2_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH2.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH2.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH2.retTy rv⌝

theorem PrepareDistanceCacheH2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH2" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH2 (PrepareDistanceCacheH2_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `PrepareDistanceCacheH3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH3_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH3.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH3.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH3.retTy rv⌝

theorem PrepareDistanceCacheH3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH3" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH3 (PrepareDistanceCacheH3_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `PrepareDistanceCacheH4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH4_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH4.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH4.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH4.retTy rv⌝

theorem PrepareDistanceCacheH4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH4" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH4 (PrepareDistanceCacheH4_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `PrepareDistanceCacheH54`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheH54_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH54.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH54.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH54.retTy rv⌝

theorem PrepareDistanceCacheH54_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheH54" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheH54 (PrepareDistanceCacheH54_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `PrepareDistanceCacheHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING.retTy rv⌝

theorem PrepareDistanceCacheHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheHROLLING" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING (PrepareDistanceCacheHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `PrepareDistanceCacheHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PrepareDistanceCacheHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING_FAST.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING_FAST.retTy rv⌝

theorem PrepareDistanceCacheHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "PrepareDistanceCacheHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_PrepareDistanceCacheHROLLING_FAST (PrepareDistanceCacheHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `RightChildIndexH10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RightChildIndexH10_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_RightChildIndexH10.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_RightChildIndexH10.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_RightChildIndexH10.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem RightChildIndexH10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "H10") "window_mask_" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "RightChildIndexH10" Brotli.BackwardReferences.sourceTU_fn_RightChildIndexH10 (RightChildIndexH10_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ShouldUseSimdHasher`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ShouldUseSimdHasher_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_ShouldUseSimdHasher.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_ShouldUseSimdHasher.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2320 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2320) g.2.2.1 (.typedef "BrotliEncoderSimdHasher" (.enumTy "BrotliEncoderSimdHasher" true)) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_ShouldUseSimdHasher.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2320) g.2.2.1 (.typedef "BrotliEncoderSimdHasher" (.enumTy "BrotliEncoderSimdHasher" true)) (.int .u32 g.2.2.2.2)

theorem ShouldUseSimdHasher_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "simd_hasher" = some (2320, (.typedef "BrotliEncoderSimdHasher" (.enumTy "BrotliEncoderSimdHasher" true))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderParams") "quality" = some (4, (.int .i32)))
    (hen0 : enumConst? prog.tags "BROTLI_SIMD_HASHER_DISABLE" = some 2)
    (hgl0 : (prog.fnStatics "ShouldUseSimdHasher" ++ prog.globalEnv).lookup "BROTLI_SIMD_HASHER_DISABLE" = none)
    (hen1 : enumConst? prog.tags "BROTLI_SIMD_HASHER_ENABLE" = some 1)
    (hgl1 : (prog.fnStatics "ShouldUseSimdHasher" ++ prog.globalEnv).lookup "BROTLI_SIMD_HASHER_ENABLE" = none) :
    PCMBodyValid prog cfg ext n "ShouldUseSimdHasher" Brotli.BackwardReferences.sourceTU_fn_ShouldUseSimdHasher (ShouldUseSimdHasher_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING.retTy rv⌝

theorem StoreHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreHROLLING" Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING (StoreHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING_FAST.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING_FAST.retTy rv⌝

theorem StoreHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_StoreHROLLING_FAST (StoreHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH10_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH10.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH10.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH10.retTy rv⌝

theorem StoreLookaheadH10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH10" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH10 (StoreLookaheadH10_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH2_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH2.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH2.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH2.retTy rv⌝

theorem StoreLookaheadH2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH2" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH2 (StoreLookaheadH2_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH3_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH3.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH3.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH3.retTy rv⌝

theorem StoreLookaheadH3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH3" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH3 (StoreLookaheadH3_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH4_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH4.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH4.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH4.retTy rv⌝

theorem StoreLookaheadH4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH4" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH4 (StoreLookaheadH4_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH40`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH40_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH40.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH40.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH40.retTy rv⌝

theorem StoreLookaheadH40_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH40" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH40 (StoreLookaheadH40_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH41`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH41_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH41.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH41.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH41.retTy rv⌝

theorem StoreLookaheadH41_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH41" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH41 (StoreLookaheadH41_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH42`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH42_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH42.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH42.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH42.retTy rv⌝

theorem StoreLookaheadH42_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH42" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH42 (StoreLookaheadH42_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH5_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH5.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH5.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH5.retTy rv⌝

theorem StoreLookaheadH5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH5" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH5 (StoreLookaheadH5_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH54`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH54_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH54.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH54.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH54.retTy rv⌝

theorem StoreLookaheadH54_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH54" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH54 (StoreLookaheadH54_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH58`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH58_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH58.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH58.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH58.retTy rv⌝

theorem StoreLookaheadH58_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH58" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH58 (StoreLookaheadH58_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH59`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH59_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH59.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH59.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH59.retTy rv⌝

theorem StoreLookaheadH59_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH59" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH59 (StoreLookaheadH59_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH6_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH6.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH6.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH6.retTy rv⌝

theorem StoreLookaheadH6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH6" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH6 (StoreLookaheadH6_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadH68`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadH68_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH68.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH68.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH68.retTy rv⌝

theorem StoreLookaheadH68_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadH68" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadH68 (StoreLookaheadH68_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING.retTy rv⌝

theorem StoreLookaheadHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadHROLLING" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING (StoreLookaheadHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreLookaheadHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreLookaheadHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING_FAST.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING_FAST.retTy rv⌝

theorem StoreLookaheadHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreLookaheadHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_StoreLookaheadHROLLING_FAST (StoreLookaheadHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreRangeHROLLING`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreRangeHROLLING_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING.retTy rv⌝

theorem StoreRangeHROLLING_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreRangeHROLLING" Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING (StoreRangeHROLLING_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreRangeHROLLING_FAST`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreRangeHROLLING_FAST_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING_FAST.params.map (·.ty)
  retTy := Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING_FAST.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING_FAST.retTy rv⌝

theorem StoreRangeHROLLING_FAST_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "StoreRangeHROLLING_FAST" Brotli.BackwardReferences.sourceTU_fn_StoreRangeHROLLING_FAST (StoreRangeHROLLING_FAST_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred.BackwardReferences

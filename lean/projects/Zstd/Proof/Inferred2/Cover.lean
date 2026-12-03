import Zstd.Code.lib.dictBuilder.«cover.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/dictBuilder/cover.c`: bodies that call functions

`COVER_map_clear`, `COVER_strict_cmp`, `COVER_strict_cmp8`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Zstd/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred2.Cover

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COVER_map_clear`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def COVER_map_clear_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Cover.sourceTU_fn_COVER_map_clear.params.map (·.ty)
  retTy := Zstd.Cover.sourceTU_fn_COVER_map_clear.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "COVER_map_pair_t" (.structTy "COVER_map_pair_t_s"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [g.2.2.2.1,  ofIntCast IntKind.i32   (if IntKind.u32.signed = true then    (BitVec.ofInt IntKind.u32.bits      (if (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).signed = true then       (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits         (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt      else       (↑(BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits           (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :        Int))).toInt   else    (↑(BitVec.ofInt IntKind.u32.bits        (if (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).signed = true then         (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits           (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt        else         (↑(BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits             (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :          Int))).toNat :     Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits (if IntKind.u32.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toNat :       Int)) *     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.u64.signed = true then         (BitVec.ofNat 64           (sizeofTy tags (CTy.typedef "COVER_map_pair_t" (CTy.structTy "COVER_map_pair_t_s")))).toInt        else         (↑(BitVec.ofNat 64             (sizeofTy tags              (CTy.typedef "COVER_map_pair_t" (CTy.structTy "COVER_map_pair_t_s")))).toNat :          Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofNat 64             (sizeofTy tags (CTy.typedef "COVER_map_pair_t" (CTy.structTy "COVER_map_pair_t_s")))).toInt          else           (↑(BitVec.ofNat 64               (sizeofTy tags                (CTy.typedef "COVER_map_pair_t" (CTy.structTy "COVER_map_pair_t_s")))).toNat :            Int))).toNat :       Int)))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Cover.sourceTU_fn_COVER_map_clear.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "COVER_map_pair_t" (.structTy "COVER_map_pair_t_s"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 12) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1)

theorem COVER_map_clear_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "COVER_map_clear" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "COVER_map_s") "data" = some (0, (.ptr (.typedef "COVER_map_pair_t" (.structTy "COVER_map_pair_t_s")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "COVER_map_s") "size" = some (12, (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "COVER_map_clear" Zstd.Cover.sourceTU_fn_COVER_map_clear (COVER_map_clear_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COVER_strict_cmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `COVER_cmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def COVER_strict_cmp_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Cover.sourceTU_fn_COVER_strict_cmp.params.map (·.ty)
  retTy := Zstd.Cover.sourceTU_fn_COVER_strict_cmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Cover.sourceTU_fn_COVER_strict_cmp.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.1)

theorem COVER_strict_cmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "COVER_strict_cmp" ++ prog.globalEnv).lookup "COVER_cmp" = none)
    (hce0 : enumConst? prog.tags "COVER_cmp" = none)
    (hcp0 : prog.fnProtos "COVER_cmp" = some ((PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "COVER_cmp" (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "COVER_strict_cmp" Zstd.Cover.sourceTU_fn_COVER_strict_cmp (COVER_strict_cmp_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COVER_strict_cmp8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `COVER_cmp8`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def COVER_strict_cmp8_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.Cover.sourceTU_fn_COVER_strict_cmp8.params.map (·.ty)
  retTy := Zstd.Cover.sourceTU_fn_COVER_strict_cmp8.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Cover.sourceTU_fn_COVER_strict_cmp8.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) (.int .u32 g.2.2.2.2.2.2.2.2.1)

theorem COVER_strict_cmp8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "COVER_strict_cmp8" ++ prog.globalEnv).lookup "COVER_cmp8" = none)
    (hce0 : enumConst? prog.tags "COVER_cmp8" = none)
    (hcp0 : prog.fnProtos "COVER_cmp8" = some ((PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "COVER_cmp8" (PCMFnSpec.handed [(.ptr (.typedef "COVER_ctx_t" (.anonStruct [("samples", (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), ("offsets", (.ptr (.typedef "size_t" (.int .u64)))), ("samplesSizes", (.ptr (.const_ (.typedef "size_t" (.int .u64))))), ("nbSamples", (.typedef "size_t" (.int .u64))), ("nbTrainSamples", (.typedef "size_t" (.int .u64))), ("nbTestSamples", (.typedef "size_t" (.int .u64))), ("suffix", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("suffixSize", (.typedef "size_t" (.int .u64))), ("freqs", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("dmerAt", (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), ("d", (.int .u32)), ("displayLevel", (.int .i32))]))), (.ptr (.const_ .void)), (.ptr (.const_ .void))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "COVER_strict_cmp8" Zstd.Cover.sourceTU_fn_COVER_strict_cmp8 (COVER_strict_cmp8_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Zstd.Proof.Inferred2.Cover

import Zstd.Code.lib.compress.«zstd_double_fast.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_double_fast.c`: bodies that call functions

`ZSTD_compressBlock_doubleFast`, `ZSTD_compressBlock_doubleFast_dictMatchState`,
`ZSTD_compressBlock_doubleFast_dictMatchState_4`,
`ZSTD_compressBlock_doubleFast_dictMatchState_5`,
`ZSTD_compressBlock_doubleFast_dictMatchState_6`,
`ZSTD_compressBlock_doubleFast_dictMatchState_7`, `ZSTD_compressBlock_doubleFast_extDict`,
`ZSTD_compressBlock_doubleFast_extDict_4`, `ZSTD_compressBlock_doubleFast_extDict_5`,
`ZSTD_compressBlock_doubleFast_extDict_6`, `ZSTD_compressBlock_doubleFast_extDict_7`,
`ZSTD_compressBlock_doubleFast_noDict_4`, `ZSTD_compressBlock_doubleFast_noDict_5`,
`ZSTD_compressBlock_doubleFast_noDict_6`, `ZSTD_compressBlock_doubleFast_noDict_7`,
`ZSTD_fillDoubleHashTable`.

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

namespace Zstd.Proof.Inferred2.ZstdDoubleFast

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_noDict_4`, `ZSTD_compressBlock_doubleFast_noDict_5`, `ZSTD_compressBlock_doubleFast_noDict_6`, `ZSTD_compressBlock_doubleFast_noDict_7`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_4" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_4" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_4" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_compressBlock_doubleFast" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_5" = none)
    (hce1 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_5" = none)
    (hcp1 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_5" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_5" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_compressBlock_doubleFast" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_6" = none)
    (hce2 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_6" = none)
    (hcp2 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_6" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_6" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_compressBlock_doubleFast" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_7" = none)
    (hce3 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_7" = none)
    (hcp3 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_7" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_7" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast (ZSTD_compressBlock_doubleFast_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, q, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_dictMatchState_4`, `ZSTD_compressBlock_doubleFast_dictMatchState_5`, `ZSTD_compressBlock_doubleFast_dictMatchState_6`, `ZSTD_compressBlock_doubleFast_dictMatchState_7`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_dictMatchState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_4" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_4" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_4" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_5" = none)
    (hce1 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_5" = none)
    (hcp1 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_5" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_5" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_6" = none)
    (hce2 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_6" = none)
    (hcp2 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_6" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_6" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_7" = none)
    (hce3 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_7" = none)
    (hcp3 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_7" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_7" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_dictMatchState" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState (ZSTD_compressBlock_doubleFast_dictMatchState_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, q, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_dictMatchState_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_dictMatchState_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_4.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_4.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_dictMatchState_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_dictMatchState_4" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_4 (ZSTD_compressBlock_doubleFast_dictMatchState_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_dictMatchState_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_dictMatchState_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_5.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_5.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_dictMatchState_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_dictMatchState_5" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_5 (ZSTD_compressBlock_doubleFast_dictMatchState_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_dictMatchState_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_dictMatchState_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_6.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_6.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_dictMatchState_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_dictMatchState_6" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_6 (ZSTD_compressBlock_doubleFast_dictMatchState_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_dictMatchState_7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_dictMatchState_7_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_7.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_7.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_7.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_dictMatchState_7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_dictMatchState_7" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_dictMatchState_7" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_dictMatchState_7 (ZSTD_compressBlock_doubleFast_dictMatchState_7_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_extDict_4`, `ZSTD_compressBlock_doubleFast_extDict_5`, `ZSTD_compressBlock_doubleFast_extDict_6`, `ZSTD_compressBlock_doubleFast_extDict_7`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_extDict_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_4" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_4" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_4" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_4" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_5" = none)
    (hce1 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_5" = none)
    (hcp1 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_5" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_5" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_6" = none)
    (hce2 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_6" = none)
    (hcp2 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_6" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_6" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_7" = none)
    (hce3 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_7" = none)
    (hcp3 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_7" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_7" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_extDict" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict (ZSTD_compressBlock_doubleFast_extDict_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, q, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_extDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_extDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_4.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_4.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_extDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict_4" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_extDict_4" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_4 (ZSTD_compressBlock_doubleFast_extDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_extDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_extDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_5.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_5.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_extDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict_5" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_extDict_5" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_5 (ZSTD_compressBlock_doubleFast_extDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_extDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_extDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_6.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_6.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_extDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict_6" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_extDict_6" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_6 (ZSTD_compressBlock_doubleFast_extDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_extDict_7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_extDict_7_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_7.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_7.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_7.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_extDict_7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_extDict_7" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_extDict_7" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_extDict_7 (ZSTD_compressBlock_doubleFast_extDict_7_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_noDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_noDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_4.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_4.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_noDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_noDict_4" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_noDict_4" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_4 (ZSTD_compressBlock_doubleFast_noDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_noDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_noDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_5.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_5.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_noDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_noDict_5" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_noDict_5" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_5 (ZSTD_compressBlock_doubleFast_noDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_noDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_noDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_6.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_6.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_noDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_noDict_6" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_noDict_6" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_6 (ZSTD_compressBlock_doubleFast_noDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_doubleFast_noDict_7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_doubleFast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_doubleFast_noDict_7_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_7.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_7.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_7.retTy rv⌝

theorem ZSTD_compressBlock_doubleFast_noDict_7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_doubleFast_noDict_7" ++ prog.globalEnv).lookup "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_doubleFast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_doubleFast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_doubleFast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_doubleFast_noDict_7" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_compressBlock_doubleFast_noDict_7 (ZSTD_compressBlock_doubleFast_noDict_7_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_fillDoubleHashTable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_fillDoubleHashTableForCDict`, `ZSTD_fillDoubleHashTableForCCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_fillDoubleHashTable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_fillDoubleHashTable.params.map (·.ty)
  retTy := Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_fillDoubleHashTable.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_fillDoubleHashTable.retTy rv⌝

theorem ZSTD_fillDoubleHashTable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_fillDoubleHashTable" ++ prog.globalEnv).lookup "ZSTD_fillDoubleHashTableForCDict" = none)
    (hce0 : enumConst? prog.tags "ZSTD_fillDoubleHashTableForCDict" = none)
    (hcp0 : prog.fnProtos "ZSTD_fillDoubleHashTableForCDict" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillDoubleHashTableForCDict" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_fillDoubleHashTable" ++ prog.globalEnv).lookup "ZSTD_fillDoubleHashTableForCCtx" = none)
    (hce1 : enumConst? prog.tags "ZSTD_fillDoubleHashTableForCCtx" = none)
    (hcp1 : prog.fnProtos "ZSTD_fillDoubleHashTableForCCtx" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillDoubleHashTableForCCtx" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1))
    (hen0 : enumConst? prog.tags "ZSTD_tfp_forCDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_fillDoubleHashTable" ++ prog.globalEnv).lookup "ZSTD_tfp_forCDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_fillDoubleHashTable" Zstd.ZstdDoubleFast.sourceTU_fn_ZSTD_fillDoubleHashTable (ZSTD_fillDoubleHashTable_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdDoubleFast

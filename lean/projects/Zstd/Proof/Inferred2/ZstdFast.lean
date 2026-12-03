import Zstd.Code.lib.compress.«zstd_fast.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_fast.c`: bodies that call functions

`ZSTD_compressBlock_fast_dictMatchState`, `ZSTD_compressBlock_fast_dictMatchState_4_0`,
`ZSTD_compressBlock_fast_dictMatchState_5_0`, `ZSTD_compressBlock_fast_dictMatchState_6_0`,
`ZSTD_compressBlock_fast_dictMatchState_7_0`, `ZSTD_compressBlock_fast_extDict`,
`ZSTD_compressBlock_fast_extDict_4_0`, `ZSTD_compressBlock_fast_extDict_5_0`,
`ZSTD_compressBlock_fast_extDict_6_0`, `ZSTD_compressBlock_fast_extDict_7_0`,
`ZSTD_compressBlock_fast_noDict_4_0`, `ZSTD_compressBlock_fast_noDict_4_1`,
`ZSTD_compressBlock_fast_noDict_5_0`, `ZSTD_compressBlock_fast_noDict_5_1`,
`ZSTD_compressBlock_fast_noDict_6_0`, `ZSTD_compressBlock_fast_noDict_6_1`,
`ZSTD_compressBlock_fast_noDict_7_0`, `ZSTD_compressBlock_fast_noDict_7_1`, `ZSTD_fillHashTable`,
`ZSTD_match4Found_branch`.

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

namespace Zstd.Proof.Inferred2.ZstdFast

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_fast_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_dictMatchState_4_0`, `ZSTD_compressBlock_fast_dictMatchState_5_0`, `ZSTD_compressBlock_fast_dictMatchState_6_0`, `ZSTD_compressBlock_fast_dictMatchState_7_0`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_dictMatchState_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_fast_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_4_0" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_4_0" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_4_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_4_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_5_0" = none)
    (hce1 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_5_0" = none)
    (hcp1 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_5_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_5_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_6_0" = none)
    (hce2 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_6_0" = none)
    (hcp2 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_6_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_6_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_7_0" = none)
    (hce3 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_7_0" = none)
    (hcp3 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_7_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_7_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_dictMatchState" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState (ZSTD_compressBlock_fast_dictMatchState_inferred_spec prog.tags P0 P1 P2 P3) := by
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

/-- `ZSTD_compressBlock_fast_dictMatchState_4_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_dictMatchState_4_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_4_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_4_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_4_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_dictMatchState_4_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState_4_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_dictMatchState_4_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_4_0 (ZSTD_compressBlock_fast_dictMatchState_4_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_dictMatchState_5_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_dictMatchState_5_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_5_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_5_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_5_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_dictMatchState_5_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState_5_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_dictMatchState_5_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_5_0 (ZSTD_compressBlock_fast_dictMatchState_5_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_dictMatchState_6_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_dictMatchState_6_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_6_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_6_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_6_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_dictMatchState_6_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState_6_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_dictMatchState_6_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_6_0 (ZSTD_compressBlock_fast_dictMatchState_6_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_dictMatchState_7_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_dictMatchState_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_dictMatchState_7_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_7_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_7_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_7_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_dictMatchState_7_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_dictMatchState_7_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_dictMatchState_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_dictMatchState_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_dictMatchState_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_dictMatchState_7_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_dictMatchState_7_0 (ZSTD_compressBlock_fast_dictMatchState_7_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_extDict_4_0`, `ZSTD_compressBlock_fast_extDict_5_0`, `ZSTD_compressBlock_fast_extDict_6_0`, `ZSTD_compressBlock_fast_extDict_7_0`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_extDict_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict.retTy rv⌝

theorem ZSTD_compressBlock_fast_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_4_0" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_4_0" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_4_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_4_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0))
    (hcl1 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_5_0" = none)
    (hce1 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_5_0" = none)
    (hcp1 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_5_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_5_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P1))
    (hcl2 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_6_0" = none)
    (hce2 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_6_0" = none)
    (hcp2 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_6_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_6_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P2))
    (hcl3 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_7_0" = none)
    (hce3 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_7_0" = none)
    (hcp3 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_7_0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_7_0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_extDict" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict (ZSTD_compressBlock_fast_extDict_inferred_spec prog.tags P0 P1 P2 P3) := by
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

/-- `ZSTD_compressBlock_fast_extDict_4_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_extDict_4_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_4_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_4_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_4_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_extDict_4_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict_4_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_extDict_4_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_4_0 (ZSTD_compressBlock_fast_extDict_4_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_extDict_5_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_extDict_5_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_5_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_5_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_5_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_extDict_5_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict_5_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_extDict_5_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_5_0 (ZSTD_compressBlock_fast_extDict_5_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_extDict_6_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_extDict_6_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_6_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_6_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_6_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_extDict_6_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict_6_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_extDict_6_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_6_0 (ZSTD_compressBlock_fast_extDict_6_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_extDict_7_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_extDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_extDict_7_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_7_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_7_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_7_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_extDict_7_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_extDict_7_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_extDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_extDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_extDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_extDict_7_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_extDict_7_0 (ZSTD_compressBlock_fast_extDict_7_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_4_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_4_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_4_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_4_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_4_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_0 (ZSTD_compressBlock_fast_noDict_4_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_4_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_4_1_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_1.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_1.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_4_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_4_1" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_4_1" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_4_1 (ZSTD_compressBlock_fast_noDict_4_1_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_5_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_5_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_5_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_5_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_5_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_0 (ZSTD_compressBlock_fast_noDict_5_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_5_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_5_1_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_1.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_1.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_5_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_5_1" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_5_1" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_5_1 (ZSTD_compressBlock_fast_noDict_5_1_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_6_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_6_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_6_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_6_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_6_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_0 (ZSTD_compressBlock_fast_noDict_6_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_6_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_6_1_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_1.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_1.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_6_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_6_1" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_6_1" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_6_1 (ZSTD_compressBlock_fast_noDict_6_1_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_7_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_7_0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_0.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_0.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_7_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_7_0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_7_0" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_0 (ZSTD_compressBlock_fast_noDict_7_0_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_compressBlock_fast_noDict_7_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_fast_noDict_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_fast_noDict_7_1_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_1.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 7).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 7).toNat : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_1.retTy rv⌝

theorem ZSTD_compressBlock_fast_noDict_7_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_fast_noDict_7_1" ++ prog.globalEnv).lookup "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_fast_noDict_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_fast_noDict_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_fast_noDict_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.int .i32)] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_fast_noDict_7_1" Zstd.ZstdFast.sourceTU_fn_ZSTD_compressBlock_fast_noDict_7_1 (ZSTD_compressBlock_fast_noDict_7_1_inferred_spec prog.tags P0) := by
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

/-- `ZSTD_fillHashTable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_fillHashTableForCDict`, `ZSTD_fillHashTableForCCtx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_fillHashTable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_fillHashTable.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_fillHashTable.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_fillHashTable.retTy rv⌝

theorem ZSTD_fillHashTable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_fillHashTable" ++ prog.globalEnv).lookup "ZSTD_fillHashTableForCDict" = none)
    (hce0 : enumConst? prog.tags "ZSTD_fillHashTableForCDict" = none)
    (hcp0 : prog.fnProtos "ZSTD_fillHashTableForCDict" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillHashTableForCDict" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_fillHashTable" ++ prog.globalEnv).lookup "ZSTD_fillHashTableForCCtx" = none)
    (hce1 : enumConst? prog.tags "ZSTD_fillHashTableForCCtx" = none)
    (hcp1 : prog.fnProtos "ZSTD_fillHashTableForCCtx" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillHashTableForCCtx" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ .void))), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32))] false .void P1))
    (hen0 : enumConst? prog.tags "ZSTD_tfp_forCDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_fillHashTable" ++ prog.globalEnv).lookup "ZSTD_tfp_forCDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_fillHashTable" Zstd.ZstdFast.sourceTU_fn_ZSTD_fillHashTable (ZSTD_fillHashTable_inferred_spec prog.tags P0 P1) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_match4Found_branch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `MEM_read32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_match4Found_branch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdFast.sourceTU_fn_ZSTD_match4Found_branch.params.map (·.ty)
  retTy := Zstd.ZstdFast.sourceTU_fn_ZSTD_match4Found_branch.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdFast.sourceTU_fn_ZSTD_match4Found_branch.retTy rv⌝

theorem ZSTD_match4Found_branch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_match4Found_branch" ++ prog.globalEnv).lookup "MEM_read32" = none)
    (hce0 : enumConst? prog.tags "MEM_read32" = none)
    (hcp0 : prog.fnProtos "MEM_read32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_read32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_match4Found_branch" Zstd.ZstdFast.sourceTU_fn_ZSTD_match4Found_branch (ZSTD_match4Found_branch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, gc0, gc1, gc2⟩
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

end Zstd.Proof.Inferred2.ZstdFast

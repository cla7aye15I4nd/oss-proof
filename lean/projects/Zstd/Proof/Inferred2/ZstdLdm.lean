import Zstd.Code.lib.compress.«zstd_ldm.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_ldm.c`: bodies that call functions

`ZSTD_ldm_fillFastTables`.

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

namespace Zstd.Proof.Inferred2.ZstdLdm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_ldm_fillFastTables`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_fillHashTable`, `ZSTD_fillDoubleHashTable`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_ldm_fillFastTables_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdLdm.sourceTU_fn_ZSTD_ldm_fillFastTables.params.map (·.ty)
  retTy := Zstd.ZstdLdm.sourceTU_fn_ZSTD_ldm_fillFastTables.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 280 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 280) g.2.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLdm.sourceTU_fn_ZSTD_ldm_fillFastTables.retTy rv⌝

theorem ZSTD_ldm_fillFastTables_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_ldm_fillFastTables" ++ prog.globalEnv).lookup "ZSTD_fillHashTable" = none)
    (hce0 : enumConst? prog.tags "ZSTD_fillHashTable" = none)
    (hcp0 : prog.fnProtos "ZSTD_fillHashTable" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillHashTable" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_ldm_fillFastTables" ++ prog.globalEnv).lookup "ZSTD_fillDoubleHashTable" = none)
    (hce1 : enumConst? prog.tags "ZSTD_fillDoubleHashTable" = none)
    (hcp1 : prog.fnProtos "ZSTD_fillDoubleHashTable" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_fillDoubleHashTable" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.const_ .void)), (.typedef "ZSTD_dictTableLoadMethod_e" (.int .u32)), (.typedef "ZSTD_tableFillPurpose_e" (.int .u32))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hen0 : enumConst? prog.tags "ZSTD_dtlm_fast" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_ldm_fillFastTables" ++ prog.globalEnv).lookup "ZSTD_dtlm_fast" = none)
    (hen1 : enumConst? prog.tags "ZSTD_tfp_forCCtx" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_ldm_fillFastTables" ++ prog.globalEnv).lookup "ZSTD_tfp_forCCtx" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_ldm_fillFastTables" Zstd.ZstdLdm.sourceTU_fn_ZSTD_ldm_fillFastTables (ZSTD_ldm_fillFastTables_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdLdm

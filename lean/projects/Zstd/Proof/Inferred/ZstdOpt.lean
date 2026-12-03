import Zstd.Code.lib.compress.«zstd_opt.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/zstd_opt.c`: bodies proved under an inferred footprint

`ZSTD_compressedLiterals`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdOpt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressedLiterals`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_compressedLiterals_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressedLiterals.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressedLiterals.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressedLiterals.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2)

theorem ZSTD_compressedLiterals_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("litFreq", (.ptr (.int .u32))), ("litLengthFreq", (.ptr (.int .u32))), ("matchLengthFreq", (.ptr (.int .u32))), ("offCodeFreq", (.ptr (.int .u32))), ("matchTable", (.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))])))), ("priceTable", (.ptr (.typedef "ZSTD_optimal_t" (.anonStruct [("price", (.int .i32)), ("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("mlen", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("litlen", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))), ("litSum", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("litLengthSum", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("matchLengthSum", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("offCodeSum", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("litSumBasePrice", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("litLengthSumBasePrice", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("matchLengthSumBasePrice", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("offCodeSumBasePrice", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("priceType", (.typedef "ZSTD_OptPrice_e" (.int .u32))), ("symbolCosts", (.ptr (.const_ (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))))), ("literalCompressionMode", (.typedef "ZSTD_ParamSwitch_e" (.int .u32)))]) "literalCompressionMode" = some (96, (.typedef "ZSTD_ParamSwitch_e" (.int .u32))))
    (hen0 : enumConst? prog.tags "ZSTD_ps_disable" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressedLiterals" ++ prog.globalEnv).lookup "ZSTD_ps_disable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressedLiterals" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressedLiterals (ZSTD_compressedLiterals_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.ZstdOpt

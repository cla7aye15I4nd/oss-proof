import Curl.Code.lib.«mprintf.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/mprintf.c`: bodies proved under an inferred footprint

`alloc_fits`, `parse_conversion`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibMprintf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `alloc_fits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def alloc_fits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.ptr (.structTy "dynbuf")) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 8) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.1 (g.2.2.2.2.1 + 24) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_alloc_fits.retTy rv⌝

theorem alloc_fits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asprintf") "b" = some (0, (.ptr (.structTy "dynbuf"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "dynbuf") "leng" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asprintf") "nstage" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "dynbuf") "toobig" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "alloc_fits" Curl.Lib.Mprintf.sourceTU_fn_alloc_fits (alloc_fits_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v2, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `parse_conversion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def parse_conversion_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Mprintf.sourceTU_fn_parse_conversion.params.map (·.ty)
  retTy := Curl.Lib.Mprintf.sourceTU_fn_parse_conversion.retTy
  ghost := BitVec 8 × BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.1 (g.2.2.1 + 0) (.int .u32) (.int .u32 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "FormatType" (.int .u32))
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Mprintf.sourceTU_fn_parse_conversion.retTy rv⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 0) (.int .u32) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "FormatType" (.int .u32))

theorem parse_conversion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "FLAGS_ALT" = some 8)
    (hgl0 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_ALT" = none)
    (hen1 : enumConst? prog.tags "MTYPE_STRING" = some 0)
    (hgl1 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_STRING" = none)
    (hen2 : enumConst? prog.tags "MTYPE_INTPTR" = some 2)
    (hgl2 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_INTPTR" = none)
    (hen3 : enumConst? prog.tags "MTYPE_PTR" = some 1)
    (hgl3 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_PTR" = none)
    (hen4 : enumConst? prog.tags "FLAGS_LONGLONG" = some 64)
    (hgl4 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_LONGLONG" = none)
    (hen5 : enumConst? prog.tags "MTYPE_LONGLONG" = some 5)
    (hgl5 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_LONGLONG" = none)
    (hen6 : enumConst? prog.tags "FLAGS_LONG" = some 32)
    (hgl6 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_LONG" = none)
    (hen7 : enumConst? prog.tags "MTYPE_LONG" = some 4)
    (hgl7 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_LONG" = none)
    (hen8 : enumConst? prog.tags "MTYPE_INT" = some 3)
    (hgl8 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_INT" = none)
    (hen9 : enumConst? prog.tags "MTYPE_LONGLONGU" = some 8)
    (hgl9 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_LONGLONGU" = none)
    (hen10 : enumConst? prog.tags "FLAGS_UNSIGNED" = some 512)
    (hgl10 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_UNSIGNED" = none)
    (hen11 : enumConst? prog.tags "MTYPE_LONGU" = some 7)
    (hgl11 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_LONGU" = none)
    (hen12 : enumConst? prog.tags "MTYPE_INTU" = some 6)
    (hgl12 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_INTU" = none)
    (hen13 : enumConst? prog.tags "FLAGS_OCTAL" = some 1024)
    (hgl13 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_OCTAL" = none)
    (hen14 : enumConst? prog.tags "FLAGS_HEX" = some 2048)
    (hgl14 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_HEX" = none)
    (hen15 : enumConst? prog.tags "FLAGS_UPPER" = some 4096)
    (hgl15 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_UPPER" = none)
    (hen16 : enumConst? prog.tags "FLAGS_CHAR" = some 131072)
    (hgl16 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_CHAR" = none)
    (hen17 : enumConst? prog.tags "FLAGS_LONGDOUBLE" = some 128)
    (hgl17 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_LONGDOUBLE" = none)
    (hen18 : enumConst? prog.tags "MTYPE_LONGDOUBLE" = some 10)
    (hgl18 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_LONGDOUBLE" = none)
    (hen19 : enumConst? prog.tags "MTYPE_DOUBLE" = some 9)
    (hgl19 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "MTYPE_DOUBLE" = none)
    (hen20 : enumConst? prog.tags "FLAGS_FLOATE" = some 262144)
    (hgl20 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_FLOATE" = none)
    (hen21 : enumConst? prog.tags "FLAGS_FLOATG" = some 524288)
    (hgl21 : (prog.fnStatics "parse_conversion" ++ prog.globalEnv).lookup "FLAGS_FLOATG" = none) :
    PCMBodyValid prog cfg ext n "parse_conversion" Curl.Lib.Mprintf.sourceTU_fn_parse_conversion (parse_conversion_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  subst _ha2
  pcm_run

end

end Curl.Proof.Inferred.LibMprintf

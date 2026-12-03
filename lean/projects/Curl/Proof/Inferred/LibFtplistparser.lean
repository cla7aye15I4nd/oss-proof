import Curl.Code.lib.«ftplistparser.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ftplistparser.c`: bodies proved under an inferred footprint

`unix_filetype`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of
`Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibFtplistparser

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `unix_filetype`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def unix_filetype_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ftplistparser.sourceTU_fn_unix_filetype.params.map (·.ty)
  retTy := Curl.Lib.Ftplistparser.sourceTU_fn_unix_filetype.retTy
  ghost := BitVec 8 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i8 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2 + 0) (.typedef "curlfiletype" (.int .u32))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ftplistparser.sourceTU_fn_unix_filetype.retTy rv⌝

theorem unix_filetype_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "CURLFILETYPE_FILE" = some 0)
    (hgl0 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_FILE" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hen2 : enumConst? prog.tags "CURLFILETYPE_DIRECTORY" = some 1)
    (hgl2 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_DIRECTORY" = none)
    (hen3 : enumConst? prog.tags "CURLFILETYPE_SYMLINK" = some 2)
    (hgl3 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_SYMLINK" = none)
    (hen4 : enumConst? prog.tags "CURLFILETYPE_NAMEDPIPE" = some 5)
    (hgl4 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_NAMEDPIPE" = none)
    (hen5 : enumConst? prog.tags "CURLFILETYPE_SOCKET" = some 6)
    (hgl5 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_SOCKET" = none)
    (hen6 : enumConst? prog.tags "CURLFILETYPE_DEVICE_CHAR" = some 4)
    (hgl6 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_DEVICE_CHAR" = none)
    (hen7 : enumConst? prog.tags "CURLFILETYPE_DEVICE_BLOCK" = some 3)
    (hgl7 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_DEVICE_BLOCK" = none)
    (hen8 : enumConst? prog.tags "CURLFILETYPE_DOOR" = some 7)
    (hgl8 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLFILETYPE_DOOR" = none)
    (hen9 : enumConst? prog.tags "CURLE_FTP_BAD_FILE_LIST" = some 87)
    (hgl9 : (prog.fnStatics "unix_filetype" ++ prog.globalEnv).lookup "CURLE_FTP_BAD_FILE_LIST" = none) :
    PCMBodyValid prog cfg ext n "unix_filetype" Curl.Lib.Ftplistparser.sourceTU_fn_unix_filetype (unix_filetype_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibFtplistparser

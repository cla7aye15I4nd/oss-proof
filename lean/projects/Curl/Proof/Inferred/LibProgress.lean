import Curl.Code.lib.«progress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/progress.c`: bodies proved under an inferred footprint

`Curl_pgrsEarlyData`, `Curl_pgrsSetDownloadSize`, `Curl_pgrsSetUploadCounter`,
`Curl_pgrsSetUploadSize`, `Curl_pgrs_deliver_inc`, `pgrs_est_percent`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibProgress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsEarlyData`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pgrsEarlyData_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsEarlyData.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsEarlyData.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 1576 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1576) (.typedef "curl_off_t" (.int .i64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsEarlyData.retTy rv⌝

theorem Curl_pgrsEarlyData_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "earlydata_sent" = some (256, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsEarlyData" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsEarlyData (Curl_pgrsEarlyData_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsSetDownloadSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pgrsSetDownloadSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetDownloadSize.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetDownloadSize.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 1788 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1456) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToRW tags g.1 (g.2.1 + 1788) (.int .u8) (.int .u8 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetDownloadSize.retTy rv⌝

theorem Curl_pgrsSetDownloadSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "dl" = some (136, (.structTy "pgrs_dir")))
    (hfl2 : fieldLayout? prog.tags (.structTy "pgrs_dir") "total_size" = some (0, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Progress") "dl_size_known" = some (468, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsSetDownloadSize" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetDownloadSize (Curl_pgrsSetDownloadSize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsSetUploadCounter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pgrsSetUploadCounter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadCounter.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadCounter.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 1360 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1360) (.typedef "curl_off_t" (.int .i64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadCounter.retTy rv⌝

theorem Curl_pgrsSetUploadCounter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "ul" = some (32, (.structTy "pgrs_dir")))
    (hfl2 : fieldLayout? prog.tags (.structTy "pgrs_dir") "cur_size" = some (8, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsSetUploadCounter" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadCounter (Curl_pgrsSetUploadCounter_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrsSetUploadSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pgrsSetUploadSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadSize.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadSize.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1] ∧ g.2.1 + 1788 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1352) (.typedef "curl_off_t" (.int .i64)) ∗
    PointsToRW tags g.1 (g.2.1 + 1788) (.int .u8) (.int .u8 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadSize.retTy rv⌝

theorem Curl_pgrsSetUploadSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "ul" = some (32, (.structTy "pgrs_dir")))
    (hfl2 : fieldLayout? prog.tags (.structTy "pgrs_dir") "total_size" = some (0, (.typedef "curl_off_t" (.int .i64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Progress") "ul_size_known" = some (468, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1))) :
    PCMBodyValid prog cfg ext n "Curl_pgrsSetUploadSize" Curl.Lib.Progress.sourceTU_fn_Curl_pgrsSetUploadSize (Curl_pgrsSetUploadSize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pgrs_deliver_inc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pgrs_deliver_inc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_deliver_inc.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_deliver_inc.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 1560 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1560) (.typedef "curl_off_t" (.int .i64)) (.int .i64 g.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_deliver_inc.retTy rv⌝

theorem Curl_pgrs_deliver_inc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "progress" = some (1320, (.structTy "Progress")))
    (hfl1 : fieldLayout? prog.tags (.structTy "Progress") "deliver" = some (240, (.typedef "curl_off_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "Curl_pgrs_deliver_inc" Curl.Lib.Progress.sourceTU_fn_Curl_pgrs_deliver_inc (Curl_pgrs_deliver_inc_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pgrs_est_percent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pgrs_est_percent_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Progress.sourceTU_fn_pgrs_est_percent.params.map (·.ty)
  retTy := Curl.Lib.Progress.sourceTU_fn_pgrs_est_percent.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2] ∧ (-9223372036854775808 ≤ g.2.toInt * 100 ∧ g.2.toInt * 100 ≤ 9223372036854775807)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Progress.sourceTU_fn_pgrs_est_percent.retTy rv⌝

theorem pgrs_est_percent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pgrs_est_percent" Curl.Lib.Progress.sourceTU_fn_pgrs_est_percent (pgrs_est_percent_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred.LibProgress

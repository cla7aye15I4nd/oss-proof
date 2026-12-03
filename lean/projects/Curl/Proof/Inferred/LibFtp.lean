import Curl.Code.lib.«ftp.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ftp.c`: bodies proved under an inferred footprint

`ftp_need_type`, `ftp_use_ssl`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibFtp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ftp_need_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def ftp_need_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ftp.sourceTU_fn_ftp_need_type.params.map (·.ty)
  retTy := Curl.Lib.Ftp.sourceTU_fn_ftp_need_type.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 288 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 288) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Ftp.sourceTU_fn_ftp_need_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 288) g.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2)

theorem ftp_need_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_ftp_ctx") "transfertype" = some (288, (.int .i8))) :
    PCMBodyValid prog cfg ext n "ftp_need_type" Curl.Lib.Ftp.sourceTU_fn_ftp_need_type (ftp_need_type_inferred_spec prog.tags) := by
  pcm_enter_ext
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

/-- `ftp_use_ssl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ftp_use_ssl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Ftp.sourceTU_fn_ftp_use_ssl.params.map (·.ty)
  retTy := Curl.Lib.Ftp.sourceTU_fn_ftp_use_ssl.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 + 329 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "Curl_scheme"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 329) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Ftp.sourceTU_fn_ftp_use_ssl.retTy rv⌝

theorem ftp_use_ssl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_ftp_ctx") "use_ssl" = some (329, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "connectdata") "scheme" = some (64, (.ptr (.const_ (.structTy "Curl_scheme")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_scheme") "flags" = some (32, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ftp_use_ssl" Curl.Lib.Ftp.sourceTU_fn_ftp_use_ssl (ftp_use_ssl_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibFtp

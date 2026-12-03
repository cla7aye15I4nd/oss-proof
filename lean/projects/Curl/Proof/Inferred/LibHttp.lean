import Curl.Code.lib.«http.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/http.c`: bodies proved under an inferred footprint

`get_http_string`, `http_may_use_1_1`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_http_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def get_http_string_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_get_http_string.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_get_http_string.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_get_http_string.retTy rv⌝

theorem get_http_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get_http_string" Curl.Lib.Http.sourceTU_fn_get_http_string (get_http_string_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `http_may_use_1_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def http_may_use_1_1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Http.sourceTU_fn_http_may_use_1_1.params.map (·.ty)
  retTy := Curl.Lib.Http.sourceTU_fn_http_may_use_1_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2604 < ptrDiffLimit ∧ g.2.2.2.1 + 638 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2600) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2604) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 638) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.Http.sourceTU_fn_http_may_use_1_1.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 2600) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2604) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 638) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2)

theorem http_may_use_1_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl2 : fieldLayout? prog.tags (.structTy "UrlState") "http_neg" = some (808, (.structTy "http_negotiation")))
    (hfl3 : fieldLayout? prog.tags (.structTy "http_negotiation") "rcvd_min" = some (0, (.int .u8)))
    (hfl4 : fieldLayout? prog.tags (.structTy "http_negotiation") "only_10" = some (4, (.bitField (.typedef "curl_bit" (.int .u32)) 1 3)))
    (hfl5 : fieldLayout? prog.tags (.structTy "connectdata") "httpversion_seen" = some (638, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "http_may_use_1_1" Curl.Lib.Http.sourceTU_fn_http_may_use_1_1 (http_may_use_1_1_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibHttp

import Nghttp2.Code.lib.«nghttp2_http.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_http.c`: bodies proved under an inferred footprint

`check_path`, `check_pseudo_header`, `expect_response_body`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_path`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_path_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Http.httpTU_fn_check_path.params.map (·.ty)
  retTy := Nghttp2.Lib.Http.httpTU_fn_check_path.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Http.httpTU_fn_check_path.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2)

theorem check_path_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "http_flags" = some (112, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "check_path" Nghttp2.Lib.Http.httpTU_fn_check_path (check_path_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_pseudo_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_pseudo_header_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Http.httpTU_fn_check_pseudo_header.params.map (·.ty)
  retTy := Nghttp2.Lib.Http.httpTU_fn_check_pseudo_header.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 + 112 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 112) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Http.httpTU_fn_check_pseudo_header.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) (.ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2)

theorem check_pseudo_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "http_flags" = some (112, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "value" = some (8, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "len" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "check_pseudo_header" Nghttp2.Lib.Http.httpTU_fn_check_pseudo_header (check_pseudo_header_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `expect_response_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def expect_response_body_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Http.httpTU_fn_expect_response_body.params.map (·.ty)
  retTy := Nghttp2.Lib.Http.httpTU_fn_expect_response_body.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Http.httpTU_fn_expect_response_body.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 108) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 112) g.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2)

theorem expect_response_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "http_flags" = some (112, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "status_code" = some (108, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) :
    PCMBodyValid prog cfg ext n "expect_response_body" Nghttp2.Lib.Http.httpTU_fn_expect_response_body (expect_response_body_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred.LibHttp

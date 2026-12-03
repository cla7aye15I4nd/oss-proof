import Curl.Code.lib.«content_encoding.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/content_encoding.c`: bodies that call functions

`deflate_do_close`, `exit_zlib`, `gzip_do_close`, `zstd_do_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibContentEncoding

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `deflate_do_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `exit_zlib`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def deflate_do_close_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.ContentEncoding.sourceTU_fn_deflate_do_close.params.map (·.ty)
  retTy := Curl.Lib.ContentEncoding.sourceTU_fn_deflate_do_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16424) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.ContentEncoding.sourceTU_fn_deflate_do_close.retTy rv⌝

theorem deflate_do_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "deflate_do_close" ++ prog.globalEnv).lookup "exit_zlib" = none)
    (hce0 : enumConst? prog.tags "exit_zlib" = none)
    (hcp0 : prog.fnProtos "exit_zlib" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "exit_zlib" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "zlib_writer") "z" = some (16424, (.typedef "z_stream" (.structTy "z_stream_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "zlib_writer") "zlib_init" = some (32, (.typedef "zlibInitState" (.int .u32))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "deflate_do_close" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "deflate_do_close" Curl.Lib.ContentEncoding.sourceTU_fn_deflate_do_close (deflate_do_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `exit_zlib`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `inflateEnd`, `process_zlib_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def exit_zlib_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.ContentEncoding.sourceTU_fn_exit_zlib.params.map (·.ty)
  retTy := Curl.Lib.ContentEncoding.sourceTU_fn_exit_zlib.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "zlibInitState" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.ContentEncoding.sourceTU_fn_exit_zlib.retTy rv⌝

theorem exit_zlib_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "exit_zlib" ++ prog.globalEnv).lookup "inflateEnd" = none)
    (hce0 : enumConst? prog.tags "inflateEnd" = none)
    (hcp0 : prog.fnProtos "inflateEnd" = some ((PCMFnSpec.handed [(.typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "inflateEnd" (PCMFnSpec.handed [(.typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "exit_zlib" ++ prog.globalEnv).lookup "process_zlib_error" = none)
    (hce1 : enumConst? prog.tags "process_zlib_error" = none)
    (hcp1 : prog.fnProtos "process_zlib_error" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "process_zlib_error" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hen0 : enumConst? prog.tags "ZLIB_UNINIT" = some 0)
    (hgl0 : (prog.fnStatics "exit_zlib" ++ prog.globalEnv).lookup "ZLIB_UNINIT" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "exit_zlib" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "exit_zlib" Curl.Lib.ContentEncoding.sourceTU_fn_exit_zlib (exit_zlib_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gzip_do_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `exit_zlib`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gzip_do_close_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.ContentEncoding.sourceTU_fn_gzip_do_close.params.map (·.ty)
  retTy := Curl.Lib.ContentEncoding.sourceTU_fn_gzip_do_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16424) : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.ContentEncoding.sourceTU_fn_gzip_do_close.retTy rv⌝

theorem gzip_do_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gzip_do_close" ++ prog.globalEnv).lookup "exit_zlib" = none)
    (hce0 : enumConst? prog.tags "exit_zlib" = none)
    (hcp0 : prog.fnProtos "exit_zlib" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "exit_zlib" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), (.ptr (.typedef "zlibInitState" (.int .u32))), (.typedef "CURLcode" (.int .u32))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "zlib_writer") "z" = some (16424, (.typedef "z_stream" (.structTy "z_stream_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "zlib_writer") "zlib_init" = some (32, (.typedef "zlibInitState" (.int .u32))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "gzip_do_close" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "gzip_do_close" Curl.Lib.ContentEncoding.sourceTU_fn_gzip_do_close (gzip_do_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `zstd_do_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_createDStream`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def zstd_do_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.ContentEncoding.sourceTU_fn_zstd_do_init.params.map (·.ty)
  retTy := Curl.Lib.ContentEncoding.sourceTU_fn_zstd_do_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))) ∗
    P0 g.2.2.2.2 []
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.ContentEncoding.sourceTU_fn_zstd_do_init.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))

theorem zstd_do_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "zstd_do_init" ++ prog.globalEnv).lookup "ZSTD_createDStream" = none)
    (hce0 : enumConst? prog.tags "ZSTD_createDStream" = none)
    (hcp0 : prog.fnProtos "ZSTD_createDStream" = some ((PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_createDStream" (PCMFnSpec.handed ([] : List CTy) false (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s")))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "zstd_writer") "zds" = some (32, (.ptr (.typedef "ZSTD_DStream" (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))))))
    (hen0 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl0 : (prog.fnStatics "zstd_do_init" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen1 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl1 : (prog.fnStatics "zstd_do_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "zstd_do_init" Curl.Lib.ContentEncoding.sourceTU_fn_zstd_do_init (zstd_do_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibContentEncoding

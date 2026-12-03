import Curl.Code.lib.«http_chunks.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/http_chunks.c`: bodies that call functions

`Curl_httpchunk_free`, `Curl_httpchunk_init`, `Curl_httpchunk_read`, `Curl_httpchunk_reset`,
`cr_chunked_close`, `cr_chunked_init`, `cw_chunked_close`, `cw_chunked_init`.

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

namespace Curl.Proof.Inferred2.LibHttpChunks

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_httpchunk_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_httpchunk_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_free.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_free.retTy rv⌝

theorem Curl_httpchunk_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_httpchunk_free" ++ prog.globalEnv).lookup "curlx_dyn_free" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_free" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_free" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_chunker") "trailer" = some (16, (.structTy "dynbuf"))) :
    PCMBodyValid prog cfg ext n "Curl_httpchunk_free" Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_free (Curl_httpchunk_free_inferred_spec prog.tags P0) := by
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

/-- `Curl_httpchunk_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_httpchunk_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_init.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1, .int .u8 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 67 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "ChunkyState" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 12) (.typedef "CHUNKcode" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.int .u8) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 67) (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4096).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4096).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_init.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "ChunkyState" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 12) (.typedef "CHUNKcode" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.int .u8) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 67) (.int .u8)

theorem Curl_httpchunk_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_httpchunk_init" ++ prog.globalEnv).lookup "curlx_dyn_init" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_init" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_init" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf")), (.typedef "size_t" (.int .u64))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_chunker") "hexindex" = some (48, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_chunker") "state" = some (8, (.typedef "ChunkyState" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_chunker") "last_code" = some (12, (.typedef "CHUNKcode" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_chunker") "trailer" = some (16, (.structTy "dynbuf")))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_chunker") "ignore_body" = some (67, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl5 : fieldLayout? prog.tags (.structTy "Curl_chunker") "in_connect" = some (67, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hen0 : enumConst? prog.tags "CHUNK_HEX" = some 0)
    (hgl0 : (prog.fnStatics "Curl_httpchunk_init" ++ prog.globalEnv).lookup "CHUNK_HEX" = none)
    (hen1 : enumConst? prog.tags "CHUNKE_OK" = some 0)
    (hgl1 : (prog.fnStatics "Curl_httpchunk_init" ++ prog.globalEnv).lookup "CHUNKE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_httpchunk_init" Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_init (Curl_httpchunk_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, v3, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_httpchunk_read`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `httpchunk_readwrite`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_httpchunk_read_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_read.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_read.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_read.retTy rv⌝

theorem Curl_httpchunk_read_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_httpchunk_read" ++ prog.globalEnv).lookup "httpchunk_readwrite" = none)
    (hce0 : enumConst? prog.tags "httpchunk_readwrite" = none)
    (hcp0 : prog.fnProtos "httpchunk_readwrite" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), (.ptr (.structTy "Curl_cwriter")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), (.ptr (.structTy "Curl_cwriter")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), (.ptr (.structTy "Curl_cwriter")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "httpchunk_readwrite" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), (.ptr (.structTy "Curl_cwriter")), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_httpchunk_read" Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_read (Curl_httpchunk_read_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, gc0⟩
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
  subst _ha4
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_httpchunk_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `curlx_dyn_reset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_httpchunk_reset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_reset.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_reset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 67 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "ChunkyState" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 12) (.typedef "CHUNKcode" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.int .u8) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 67) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_reset.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "ChunkyState" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 12) (.typedef "CHUNKcode" (.int .u32)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.int .u8) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 67) (.int .u8)

theorem Curl_httpchunk_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_httpchunk_reset" ++ prog.globalEnv).lookup "curlx_dyn_reset" = none)
    (hce0 : enumConst? prog.tags "curlx_dyn_reset" = none)
    (hcp0 : prog.fnProtos "curlx_dyn_reset" = some ((PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "curlx_dyn_reset" (PCMFnSpec.handed [(.ptr (.structTy "dynbuf"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_chunker") "hexindex" = some (48, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_chunker") "state" = some (8, (.typedef "ChunkyState" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_chunker") "last_code" = some (12, (.typedef "CHUNKcode" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_chunker") "trailer" = some (16, (.structTy "dynbuf")))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_chunker") "ignore_body" = some (67, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hen0 : enumConst? prog.tags "CHUNK_HEX" = some 0)
    (hgl0 : (prog.fnStatics "Curl_httpchunk_reset" ++ prog.globalEnv).lookup "CHUNK_HEX" = none)
    (hen1 : enumConst? prog.tags "CHUNKE_OK" = some 0)
    (hgl1 : (prog.fnStatics "Curl_httpchunk_reset" ++ prog.globalEnv).lookup "CHUNKE_OK" = none) :
    PCMBodyValid prog cfg ext n "Curl_httpchunk_reset" Curl.Lib.HttpChunks.sourceTU_fn_Curl_httpchunk_reset (Curl_httpchunk_reset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, v3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_chunked_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_chunked_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_close.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_chunked_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_chunked_close" ++ prog.globalEnv).lookup "Curl_bufq_free" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_free" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_free" (PCMFnSpec.handed [(.ptr (.structTy "bufq"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "chunked_reader") "chunkbuf" = some (32, (.structTy "bufq"))) :
    PCMBodyValid prog cfg ext n "cr_chunked_close" Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_close (cr_chunked_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cr_chunked_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_bufq_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cr_chunked_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_init.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int))).toNat :         Int)) *       if IntKind.i32.signed = true then        (BitVec.ofInt IntKind.i32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt       else        (↑(BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :         Int))).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 64).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 64).toNat : Int))).toNat :           Int)) *         if IntKind.i32.signed = true then          (BitVec.ofInt IntKind.i32.bits            (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toInt         else          (↑(BitVec.ofInt IntKind.i32.bits              (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1024).toInt              else (↑(BitVec.ofInt IntKind.i32.bits 1024).toNat : Int))).toNat :           Int))).toNat :     Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int)),  Val.int IntKind.i32   (BitVec.ofInt IntKind.i32.bits    ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *     2 ^      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)).toNat))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_init.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cr_chunked_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cr_chunked_init" ++ prog.globalEnv).lookup "Curl_bufq_init2" = none)
    (hce0 : enumConst? prog.tags "Curl_bufq_init2" = none)
    (hcp0 : prog.fnProtos "Curl_bufq_init2" = some ((PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_bufq_init2" (PCMFnSpec.handed [(.ptr (.structTy "bufq")), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .i32)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_creader") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "chunked_reader") "chunkbuf" = some (32, (.structTy "bufq")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cr_chunked_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cr_chunked_init" Curl.Lib.HttpChunks.sourceTU_fn_cr_chunked_init (cr_chunked_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cw_chunked_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_httpchunk_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cw_chunked_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_close.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem cw_chunked_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cw_chunked_close" ++ prog.globalEnv).lookup "Curl_httpchunk_free" = none)
    (hce0 : enumConst? prog.tags "Curl_httpchunk_free" = none)
    (hcp0 : prog.fnProtos "Curl_httpchunk_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_httpchunk_free" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cwriter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "chunked_writer") "ch" = some (32, (.structTy "Curl_chunker"))) :
    PCMBodyValid prog cfg ext n "cw_chunked_close" Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_close (cw_chunked_close_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cw_chunked_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_httpchunk_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cw_chunked_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_init.params.map (·.ty)
  retTy := Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 362 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 362) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 32) : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_init.retTy rv⌝

theorem cw_chunked_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cw_chunked_init" ++ prog.globalEnv).lookup "Curl_httpchunk_init" = none)
    (hce0 : enumConst? prog.tags "Curl_httpchunk_init" = none)
    (hcp0 : prog.fnProtos "Curl_httpchunk_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), .bool, .bool] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), .bool, .bool] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), .bool, .bool] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_httpchunk_init" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_chunker")), .bool, .bool] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cwriter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_easy") "req" = some (136, (.structTy "SingleRequest")))
    (hfl2 : fieldLayout? prog.tags (.structTy "SingleRequest") "chunk" = some (226, (.bitField (.typedef "curl_bit" (.int .u32)) 1 4)))
    (hfl3 : fieldLayout? prog.tags (.structTy "chunked_writer") "ch" = some (32, (.structTy "Curl_chunker")))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cw_chunked_init" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cw_chunked_init" Curl.Lib.HttpChunks.sourceTU_fn_cw_chunked_init (cw_chunked_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibHttpChunks

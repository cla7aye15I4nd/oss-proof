import Nghttp2.Code.lib.«nghttp2_frame.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_frame.c`: bodies that call functions

`nghttp2_frame_altsvc_free`, `nghttp2_frame_goaway_free`, `nghttp2_frame_headers_free`,
`nghttp2_frame_origin_free`, `nghttp2_frame_pack_frame_hd`, `nghttp2_frame_ping_init`,
`nghttp2_frame_priority_update_free`, `nghttp2_frame_push_promise_free`,
`nghttp2_frame_settings_free`, `nghttp2_frame_unpack_priority_payload`, `nghttp2_nv_array_del`,
`nv_compar`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred2.LibFrame

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_altsvc_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_altsvc_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_altsvc_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_altsvc_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_altsvc_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1

theorem nghttp2_frame_altsvc_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_altsvc_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("payload", (.ptr .void))]) "payload" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("origin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("origin_len", (.typedef "size_t" (.int .u64))), ("field_value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("field_value_len", (.typedef "size_t" (.int .u64)))]) "origin" = some (0, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_altsvc_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_altsvc_free (nghttp2_frame_altsvc_free_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_goaway_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_goaway_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_goaway_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_goaway_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_goaway_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.1

theorem nghttp2_frame_goaway_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_goaway_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("last_stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("error_code", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("opaque_data", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("opaque_data_len", (.typedef "size_t" (.int .u64))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "opaque_data" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_goaway_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_goaway_free (nghttp2_frame_goaway_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `nghttp2_frame_headers_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_nv_array_del`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_headers_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_headers_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_headers_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_headers_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))) g.2.2.2.2.2.1

theorem nghttp2_frame_headers_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_headers_free" ++ prog.globalEnv).lookup "nghttp2_nv_array_del" = none)
    (hce0 : enumConst? prog.tags "nghttp2_nv_array_del" = none)
    (hcp0 : prog.fnProtos "nghttp2_nv_array_del" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_nv_array_del" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("padlen", (.typedef "size_t" (.int .u64))), ("pri_spec", (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("nva", (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), ("nvlen", (.typedef "size_t" (.int .u64))), ("cat", (.typedef "nghttp2_headers_category" (.int .u32)))]) "nva" = some (40, (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_headers_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_headers_free (nghttp2_frame_headers_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `nghttp2_frame_origin_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_origin_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_origin_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_origin_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_origin_entry" (.anonStruct [("origin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("origin_len", (.typedef "size_t" (.int .u64)))]))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_origin_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_origin_entry" (.anonStruct [("origin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("origin_len", (.typedef "size_t" (.int .u64)))]))) g.2.2.2.2.2.2.2.1

theorem nghttp2_frame_origin_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_origin_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("payload", (.ptr .void))]) "payload" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("nov", (.typedef "size_t" (.int .u64))), ("ov", (.ptr (.typedef "nghttp2_origin_entry" (.anonStruct [("origin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("origin_len", (.typedef "size_t" (.int .u64)))]))))]) "ov" = some (8, (.ptr (.typedef "nghttp2_origin_entry" (.anonStruct [("origin", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("origin_len", (.typedef "size_t" (.int .u64)))]))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_origin_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_origin_free (nghttp2_frame_origin_free_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_pack_frame_hd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
No specification is known here for `nghttp2_put_uint32be`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_frame_pack_frame_hd_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_pack_frame_hd.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_pack_frame_hd.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 32 × BitVec 8 × BitVec 8 × BlockMeta × List UInt8 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 13 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.1.length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.1.length → 3 < g.2.2.2.2.2.2.2.2.2.2.1.length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.1.length → 3 < g.2.2.2.2.2.2.2.2.2.2.1.length → 4 < (g.2.2.2.2.2.2.2.2.2.2.1.set 3 { toBitVec := g.2.2.2.2.2.2.2.1 }).length) ∧ (0 < g.2.2.2.2.2.2.2.2.2.2.1.length →  3 < g.2.2.2.2.2.2.2.2.2.2.1.length →   4 < (g.2.2.2.2.2.2.2.2.2.2.1.set 3 { toBitVec := g.2.2.2.2.2.2.2.1 }).length → 5 < ((g.2.2.2.2.2.2.2.2.2.2.1.set 3 { toBitVec := g.2.2.2.2.2.2.2.1 }).set 4 { toBitVec := g.2.2.2.2.2.2.2.2.1 }).length)⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 13) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    BlockInfo g.1 g.2.2.2.2.2.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + (BitVec.ofInt IntKind.i32.bits 0).toInt.toNat) : Int)),  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.u64.signed = true then     (if (BinOp.shl == BinOp.shl) = true then       BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)) <<<        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)).toNat      else       BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)) >>>        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)).toNat).toInt    else     (↑(if (BinOp.shl == BinOp.shl) = true then         BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)) <<<          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)).toNat        else         BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.1.toNat : Int)) >>>          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)).toNat).toNat :      Int)))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + (BitVec.ofInt IntKind.i32.bits 5).toInt.toNat) : Int)),  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits (if IntKind.i32.signed = true then g.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_pack_frame_hd.retTy rv⌝

theorem nghttp2_frame_pack_frame_hd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_pack_frame_hd" ++ prog.globalEnv).lookup "nghttp2_put_uint32be" = none)
    (hce0 : enumConst? prog.tags "nghttp2_put_uint32be" = none)
    (hcp0 : prog.fnProtos "nghttp2_put_uint32be" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_put_uint32be" (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "length" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "type" = some (12, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "flags" = some (13, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "stream_id" = some (8, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_pack_frame_hd" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_pack_frame_hd (nghttp2_frame_pack_frame_hd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v3, v1, v2, bi0, bs0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_ping_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_frame_hd_init`, `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_frame_ping_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_ping_init.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_ping_init.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 +       memberBit 0         (if           (CTy.typedef "nghttp2_frame_hd"               (CTy.anonStruct                [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                 ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("reserved",                  CTy.typedef "uint8_t"                   (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "nghttp2_frame_hd"             (CTy.anonStruct              [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),               ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))         else          sizeofTy tags           (CTy.typedef "nghttp2_frame_hd"            (CTy.anonStruct             [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),              ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),              ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))         (max 1          (alignofTy tags           (CTy.typedef "nghttp2_frame_hd"            (CTy.anonStruct             [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),              ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),              ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))         (CTy.typedef "nghttp2_frame_hd"           (CTy.anonStruct            [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),             ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),             ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),             ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),             ("reserved",              CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth? /        8) :     Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt 32 6).toInt else (↑(BitVec.ofInt 32 6).toNat : Int)),  Val.int IntKind.u8 g.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "nghttp2_frame_hd"                 (CTy.anonStruct                  [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                   ("stream_id",                    CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                   ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                   ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                   ("reserved",                    CTy.typedef "uint8_t"                     (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.isSome =              true then            max 1             (alignofTy tags              (CTy.typedef "nghttp2_frame_hd"               (CTy.anonStruct                [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                 ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))           else            sizeofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))           (max 1            (alignofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))           (CTy.typedef "nghttp2_frame_hd"             (CTy.anonStruct              [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),               ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("reserved",                CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth? +          (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved",                 CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.getD           (8 *            sizeofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))         (if           ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array               (some 8)).bitWidth?.isSome =            true then          max 1           (alignofTy tags            ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array (some 8)))         else          sizeofTy tags           ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array (some 8)))         (max 1          (alignofTy tags           ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array (some 8))))         ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array (some 8)).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofNat 64    (sizeofTy tags ((CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))).array (some 8))))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_ping_init.retTy rv⌝

theorem nghttp2_frame_ping_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_ping_init" ++ prog.globalEnv).lookup "nghttp2_frame_hd_init" = none)
    (hce0 : enumConst? prog.tags "nghttp2_frame_hd_init" = none)
    (hcp0 : prog.fnProtos "nghttp2_frame_hd_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_frame_hd_init" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64)), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp2_frame_ping_init" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce1 : enumConst? prog.tags "memcpy" = none)
    (hcp1 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P1))
    (hen0 : enumConst? prog.tags "NGHTTP2_PING" = some 6)
    (hgl0 : (prog.fnStatics "nghttp2_frame_ping_init" ++ prog.globalEnv).lookup "NGHTTP2_PING" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_ping_init" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_ping_init (nghttp2_frame_ping_init_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_priority_update_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_priority_update_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_priority_update_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_priority_update_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_priority_update_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1

theorem nghttp2_frame_priority_update_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_priority_update_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("payload", (.ptr .void))]) "payload" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("field_value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("field_value_len", (.typedef "size_t" (.int .u64)))]) "field_value" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_priority_update_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_priority_update_free (nghttp2_frame_priority_update_free_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_frame_push_promise_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_nv_array_del`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_push_promise_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_push_promise_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_push_promise_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_push_promise_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))) g.2.2.2.2.2.1

theorem nghttp2_frame_push_promise_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_push_promise_free" ++ prog.globalEnv).lookup "nghttp2_nv_array_del" = none)
    (hce0 : enumConst? prog.tags "nghttp2_nv_array_del" = none)
    (hcp0 : prog.fnProtos "nghttp2_nv_array_del" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_nv_array_del" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("padlen", (.typedef "size_t" (.int .u64))), ("nva", (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), ("nvlen", (.typedef "size_t" (.int .u64))), ("promised_stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "nva" = some (24, (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_push_promise_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_push_promise_free (nghttp2_frame_push_promise_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `nghttp2_frame_settings_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_frame_settings_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_settings_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_settings_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_settings_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))) g.2.2.2.2.2.1

theorem nghttp2_frame_settings_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_settings_free" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd", (.typedef "nghttp2_frame_hd" (.anonStruct [("length", (.typedef "size_t" (.int .u64))), ("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("type", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("reserved", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), ("niv", (.typedef "size_t" (.int .u64))), ("iv", (.ptr (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))))]) "iv" = some (24, (.ptr (.typedef "nghttp2_settings_entry" (.anonStruct [("settings_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("value", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))]))))) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_settings_free" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_settings_free (nghttp2_frame_settings_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `nghttp2_frame_unpack_priority_payload`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_frame_unpack_priority_spec`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_frame_unpack_priority_payload_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_unpack_priority_payload.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_unpack_priority_payload.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "nghttp2_frame_hd"                 (CTy.anonStruct                  [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                   ("stream_id",                    CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                   ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                   ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                   ("reserved",                    CTy.typedef "uint8_t"                     (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.isSome =              true then            max 1             (alignofTy tags              (CTy.typedef "nghttp2_frame_hd"               (CTy.anonStruct                [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                 ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                 ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))           else            sizeofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))           (max 1            (alignofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))           (CTy.typedef "nghttp2_frame_hd"             (CTy.anonStruct              [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),               ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),               ("reserved",                CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth? +          (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved",                 CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.getD           (8 *            sizeofTy tags             (CTy.typedef "nghttp2_frame_hd"              (CTy.anonStruct               [("length", CTy.typedef "size_t" (CTy.int IntKind.u64)),                ("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                ("type", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("flags", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8))),                ("reserved", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))         (if           (CTy.typedef "nghttp2_priority_spec"               (CTy.anonStruct                [("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                 ("weight", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),                 ("exclusive",                  CTy.typedef "uint8_t"                   (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "nghttp2_priority_spec"             (CTy.anonStruct              [("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),               ("weight", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),               ("exclusive", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))         else          sizeofTy tags           (CTy.typedef "nghttp2_priority_spec"            (CTy.anonStruct             [("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("weight", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("exclusive", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])))         (max 1          (alignofTy tags           (CTy.typedef "nghttp2_priority_spec"            (CTy.anonStruct             [("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("weight", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),              ("exclusive", CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))]))))         (CTy.typedef "nghttp2_priority_spec"           (CTy.anonStruct            [("stream_id", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),             ("weight", CTy.typedef "int32_t" (CTy.typedef "__int32_t" (CTy.int IntKind.i32))),             ("exclusive",              CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (CTy.int IntKind.u8)))])).bitWidth? /        8) :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_unpack_priority_payload.retTy rv⌝

theorem nghttp2_frame_unpack_priority_payload_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_frame_unpack_priority_payload" ++ prog.globalEnv).lookup "nghttp2_frame_unpack_priority_spec" = none)
    (hce0 : enumConst? prog.tags "nghttp2_frame_unpack_priority_spec" = none)
    (hcp0 : prog.fnProtos "nghttp2_frame_unpack_priority_spec" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_frame_unpack_priority_spec" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_priority_spec" (.anonStruct [("stream_id", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("weight", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("exclusive", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_frame_unpack_priority_payload" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_frame_unpack_priority_payload (nghttp2_frame_unpack_priority_payload_inferred_spec prog.tags P0) := by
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

/-- `nghttp2_nv_array_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_nv_array_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_nv_array_del.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nghttp2_nv_array_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nghttp2_nv_array_del.retTy rv⌝

theorem nghttp2_nv_array_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_nv_array_del" ++ prog.globalEnv).lookup "nghttp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "nghttp2_mem_free" = none)
    (hcp0 : prog.fnProtos "nghttp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_mem_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_nv_array_del" Nghttp2.Lib.Frame.frameTU_fn_nghttp2_nv_array_del (nghttp2_nv_array_del_inferred_spec prog.tags P0) := by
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

/-- `nv_compar`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `bytes_compar`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nv_compar_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Frame.frameTU_fn_nv_compar.params.map (·.ty)
  retTy := Nghttp2.Lib.Frame.frameTU_fn_nv_compar.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × BitVec 64 × BitVec 64 × Val × Val × BitVec 64 × BitVec 64 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Frame.frameTU_fn_nv_compar.retTy rv⌝

theorem nv_compar_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nv_compar" ++ prog.globalEnv).lookup "bytes_compar" = none)
    (hce0 : enumConst? prog.tags "bytes_compar" = none)
    (hcp0 : prog.fnProtos "bytes_compar" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "bytes_compar" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "name" = some (0, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "namelen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "value" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "valuelen" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nv_compar" Nghttp2.Lib.Frame.frameTU_fn_nv_compar (nv_compar_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v4, v1, v5, v2, v6, v3, v7, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibFrame
